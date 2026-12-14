import Quintessence.Persistence.ShadowRoot

/-!
# Stage D round 2, P-B1: crash at every point of a multi-block atomic operation, under
# adversarial reordering AND per-sector tearing (model D_T with SA)

Status: **Machine-checked** (no `sorry`, `admit`, `axiom` or `native_decide`). Adds nothing to the
frozen core; it imports only the candidate-neutral persistence model (`Quintessence.Persistence`).
Used by `validation/results/round2/P-B1.md`.

Contents.
1. `dtCrash` / `fmDT S U`: challenge v2 §0.1 tearing mode D_T, as a `FailureModel` of the persistence
   model. A block is `S + 1` sectors (`Fin (S+1) → U`); at a crash every (block, sector) independently
   holds its epoch-start content or that sector of ANY ONE write to the block issued in the epoch.
   Single-sector atomicity (SA) is the declared assumption: a sector value is never itself mixed.
   The barrier is honest (`honestFlushes`).
   * `reorder_sub_dt`: model D (= FA-2's `reorderCrash`, PA1.MediumD) is contained in D_T.
   * `dt_not_crashSubset`: D_T with two sectors does NOT satisfy FA-2 `CrashSubset`. So tearing is
     outside FA-2 as worded ("no torn blocks"); FS-16.4 is parametric in the failure model, so a
     backend proved `Correct (fmDT S U)` is admissible for it.
2. `crash_epochs_gen`: crash anatomy of an epoch program under an honest flush and ANY crash relation.
3. `cowT`: shadow-root copy-on-write on raw sector blocks (the root's live datum is in sector 0;
   pages are whole multi-sector blocks); `cowT_crash`, `cowT_correct : Correct (fmDT S C) cowT`.
4. B1 itself: accounts and counter in pairwise distinct blocks (`acct_blocks_distinct`), `xfer`,
   and `b1_DT`: for EVERY crash point `k` (all naturals, so every prefix of the action sequence and
   every point after acknowledgement), EVERY D_T outcome, any number of interrupted recoveries and one
   complete recovery, the recovered abstract state is `s0` or `s1 = xfer s0`, is `s1` once acknowledged,
   and satisfies B1's arithmetic clauses (`b1_props`). `b1_generic` is the same for every backend
   that is `Correct` under any failure model (FS-16.4 admissibility), e.g. the spec's own `cow`
   under FA-1/FA-2 (`b1_D_cow`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Quintessence.Validation.PB1

open Quintessence.Persistence

/-! ## 1. Model D_T as a failure model -/

/-- A block of `S + 1` sectors. -/
abbrev SBlk (S : Nat) (U : Type) := Fin (S + 1) → U

section DT
variable {S : Nat} {U : Type}

/-- D_T crash relation (per-sector choice, SA). -/
def dtCrash (d : Img (SBlk S U)) (p : List (Nat × SBlk S U)) (img : Img (SBlk S U)) : Prop :=
  ∀ a (i : Fin (S + 1)), img a i = d a i ∨ ∃ v, (a, v) ∈ p ∧ img a i = v i

/-- **FM-DT**: honest barrier, per-sector tearing crash. -/
def fmDT (S : Nat) (U : Type) : FailureModel (SBlk S U) := ⟨honestFlushes, dtCrash⟩

theorem fmDT_honest : HonestFlush (fmDT S U) := fun _ _ _ h => h

theorem applyW_cases' {V : Type} (d : Img V) (s : List (Nat × V)) (x : Nat) :
    applyW d s x = d x ∨ (x, applyW d s x) ∈ s := by
  induction s generalizing d with
  | nil => exact Or.inl rfl
  | cons w s ih =>
    show applyW (upd d w.1 w.2) s x = d x ∨ (x, applyW (upd d w.1 w.2) s x) ∈ w :: s
    rcases ih (upd d w.1 w.2) with h | h
    · rw [h]
      unfold upd
      by_cases hx : x = w.1
      · subst hx; simp
      · simp [hx]
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- Model D (FA-2's reorder crash, block granularity) is contained in D_T. -/
theorem reorder_sub_dt (d : Img (SBlk S U)) (p : List (Nat × SBlk S U)) (img : Img (SBlk S U))
    (h : reorderCrash d p img) : dtCrash d p img := by
  obtain ⟨s, hs, rfl⟩ := h
  intro a i
  rcases applyW_cases' d s a with e | e
  · exact Or.inl (by rw [e])
  · exact Or.inr ⟨_, hs _ e, rfl⟩

/-- **Tearing is outside FA-2.** With two sectors, D_T admits a block that is half old, half new,
which no list of issued writes produces. -/
theorem dt_not_crashSubset : ¬ CrashSubset (fmDT 1 Nat) := by
  intro hc
  let d : Img (SBlk 1 Nat) := fun _ _ => 0
  let v : SBlk 1 Nat := fun _ => 1
  let m : SBlk 1 Nat := fun i => if i.val = 0 then 1 else 0
  have hcr : dtCrash d [(0, v)] (upd d 0 m) := by
    intro a i
    by_cases ha : a = 0
    · subst ha
      by_cases hi : i.val = 0
      · have hi0 : i = 0 := Fin.ext hi
        subst hi0
        exact Or.inr ⟨v, List.mem_singleton_self _, by simp [upd, m, v]⟩
      · have hi' : i ≠ 0 := fun e => hi (by subst e; rfl)
        exact Or.inl (by simp [upd, m, d, hi'])
    · exact Or.inl (by simp [upd, ha])
  obtain ⟨s, hs, himg⟩ := hc _ _ _ hcr
  rcases applyW_single d 0 v s hs with e | e
  · have := congrFun (congrFun (himg.trans e) 0) 0
    simp [upd, m, d] at this
  · have := congrFun (congrFun (himg.trans e) 0) 1
    simp [upd, m, v] at this

/-- Blocks no pending write addresses are unchanged. -/
theorem dt_frame {d img : Img (SBlk S U)} {p : List (Nat × SBlk S U)} (h : dtCrash d p img) {a : Nat}
    (hp : ∀ w ∈ p, w.1 ≠ a) : img a = d a := by
  funext i
  rcases h a i with e | ⟨v, hv, _⟩
  · exact e
  · exact absurd rfl (hp _ hv)

theorem dt_nil {d img : Img (SBlk S U)} {p : List (Nat × SBlk S U)} (h : dtCrash d p img)
    (hp : ∀ w ∈ p, w ∈ ([] : List (Nat × SBlk S U))) : img = d := by
  funext a
  exact dt_frame h (fun w hw => absurd (hp w hw) (by simp))

end DT

/-! ## 2. Crash anatomy of epoch programs, for any crash relation -/

theorem crash_epochs_gen {V : Type} {fm : FailureModel V} (hf : HonestFlush fm) :
    ∀ (es : List (List (Nat × V))) (d : Img V) (k : Nat) (img : Img V),
      CrashAfter fm d (epochProg es) k img →
      ∃ i p, i ≤ es.length ∧ (∀ w ∈ p, w ∈ (es.drop i).headD []) ∧
        fm.crashes (durAfter d (es.take i)) p img ∧
        (∀ j, j ≤ es.length → (epochProg (es.take j)).length ≤ k → j ≤ i) := by
  intro es
  induction es with
  | nil =>
    intro d k img ⟨dev, hx, hcr⟩
    have hx' : Exec fm ⟨d, []⟩ [] dev := by simpa [epochProg] using hx
    have := exec_nil_inv hx'; subst this
    exact ⟨0, [], Nat.le_refl _, by simp, by simpa [durAfter] using hcr,
      fun j hj _ => by simp at hj; omega⟩
  | cons e es ih =>
    intro d k img ⟨dev, hx, hcr⟩
    by_cases hk : k ≤ e.length
    · have hx' : Exec fm ⟨d, []⟩ (wr (e.take k)) dev := by
        rw [epochProg, take_wr_le e _ k hk] at hx; exact hx
      have := exec_wr_only _ _ _ _ hx'; subst this
      refine ⟨0, e.take k, Nat.zero_le _, fun w hw => List.mem_of_mem_take hw,
        by simpa [durAfter] using hcr, ?_⟩
      intro j _ hjk
      cases j with
      | zero => exact Nat.le_refl _
      | succ j =>
        simp [epochProg, length_wr] at hjk
        omega
    · obtain ⟨j, rfl⟩ : ∃ j, k = e.length + 1 + j := ⟨k - e.length - 1, by omega⟩
      have hx1 : Exec fm ⟨d, []⟩ (wr e ++ .flush :: (epochProg es).take j) dev := by
        rw [epochProg, take_wr_gt] at hx; exact hx
      have hx2 := exec_wr (fm := fm) e d [] _ dev hx1
      have hx3 := exec_flush_inv hf (by simpa using hx2)
      obtain ⟨i, p, hi, hp, himg, hj⟩ := ih (applyW d e) j img ⟨dev, hx3, hcr⟩
      refine ⟨i + 1, p, by simp; omega, by simpa using hp, by simpa [durAfter] using himg, ?_⟩
      intro j' hj' hlen
      cases j' with
      | zero => omega
      | succ j' =>
        simp [epochProg, length_wr] at hlen
        have := hj j' (by simp at hj'; omega) (by omega)
        omega

/-! ## 3. Shadow-root copy-on-write on raw sector blocks -/

/-- Sector contents: a root datum, a data sector, or padding. -/
inductive RSec (C : Type) where
  | rt (b : Bool) (n : Nat)
  | dt (c : C)
  | pad

section CowT
variable {S : Nat} {C : Type}

abbrev TB (S : Nat) (C : Type) := SBlk S (RSec C)

/-- The root block: every sector carries the root datum; recovery reads sector 0 only, which is
atomic by SA. -/
def rootBlk (b : Bool) (n : Nat) : TB S C := fun _ => .rt b n

def tRecover (img : Img (TB S C)) : Option (List (TB S C)) :=
  match img 0 0 with
  | .rt b n => readAt (slot b) some img 0 n
  | _ => none

def tAct (img : Img (TB S C)) : Bool :=
  match img 0 0 with
  | .rt b _ => b
  | _ => false

def tPages (d : Img (TB S C)) (s' : List (TB S C)) : List (Nat × TB S C) :=
  writesAt (slot (!tAct d)) id 0 s'

def tEpochs (d : Img (TB S C)) (s' : List (TB S C)) : List (List (Nat × TB S C)) :=
  [tPages d s', [(0, rootBlk (!tAct d) s'.length)]]

/-- **cowT**: write the new pages (whole multi-sector blocks) to the inactive slot, barrier, write
the root block, barrier, acknowledge. No checksum is used. -/
def cowT : Mechanism (List (TB S C)) (TB S C) where
  recover := tRecover
  clean := fun _ => True
  prog d s' := epochProg (tEpochs d s')
  ackAt d s' := (epochProg (tEpochs d s')).length
  repair _ := []

theorem tRecover_some {d : Img (TB S C)} {s : List (TB S C)} (h : tRecover d = some s) :
    ∃ n, d 0 0 = .rt (tAct d) n ∧ readAt (slot (tAct d)) some d 0 n = some s := by
  unfold tRecover at h
  unfold tAct
  split at h
  · rename_i b n e; rw [e]; exact ⟨n, rfl, h⟩
  · simp at h

theorem tRecover_frame {d img : Img (TB S C)} (h0 : img 0 0 = d 0 0)
    (hs : ∀ i, img (slot (tAct d) i) = d (slot (tAct d) i)) {s : List (TB S C)}
    (hr : tRecover d = some s) : tRecover img = some s := by
  obtain ⟨n, hn, hrd⟩ := tRecover_some hr
  unfold tRecover
  rw [h0, hn]
  show readAt (slot (tAct d)) some img 0 n = some s
  rw [readAt_congr _ _ hs]; exact hrd

theorem tPages_avoid (d : Img (TB S C)) (s' : List (TB S C)) :
    ∀ w ∈ tPages d s', w.1 ≠ 0 ∧ ∀ i, w.1 ≠ slot (tAct d) i := by
  intro w hw
  obtain ⟨j, x, _, rfl⟩ := mem_writesAt _ _ s' 0 w hw
  refine ⟨slot_ne_zero _ _, fun i => slot_ne_slot (by cases tAct d <;> simp) _ _⟩

/-- A torn crash confined to the inactive slot changes nothing recovery reads. -/
theorem tInactive {d img : Img (TB S C)} {s' : List (TB S C)} {p : List (Nat × TB S C)}
    (hp : ∀ w ∈ p, w ∈ tPages d s') (hcr : dtCrash d p img) {s : List (TB S C)}
    (hr : tRecover d = some s) : tRecover img = some s := by
  apply tRecover_frame _ _ hr
  · rw [dt_frame hcr (fun w hw => (tPages_avoid d s' w (hp w hw)).1)]
  · intro i; exact dt_frame hcr (fun w hw => (tPages_avoid d s' w (hp w hw)).2 i)

theorem tPublished (d : Img (TB S C)) (s' : List (TB S C)) :
    tRecover (upd (applyW d (tPages d s')) 0 (rootBlk (!tAct d) s'.length)) = some s' := by
  unfold tRecover
  rw [upd_same]
  show readAt (slot (!tAct d)) some (upd (applyW d (tPages d s')) 0 (rootBlk (!tAct d) s'.length))
    0 s'.length = some s'
  rw [readAt_congr (slot (!tAct d)) some (img' := applyW d (tPages d s'))
    (fun i => upd_other _ _ _ _ (slot_ne_zero _ _))]
  exact readAt_writesAt (slot (!tAct d)) id some (slot_inj _) (fun _ => rfl) s' d 0

/-- Recovery reads only sector 0 of block 0 and blocks other than 0. -/
theorem tRecover_congr {img e : Img (TB S C)} (h0 : img 0 0 = e 0 0)
    (h : ∀ a, a ≠ 0 → img a = e a) : tRecover img = tRecover e := by
  unfold tRecover
  rw [h0]
  cases e 0 0 with
  | rt b n => exact readAt_congr _ _ (fun i => h _ (slot_ne_zero _ _)) 0 n
  | dt _ => rfl
  | pad => rfl

/-- **Crash anatomy of a cowT commit under D_T (SA).** -/
theorem cowT_crash {d img : Img (TB S C)} {s s' : List (TB S C)} {k : Nat}
    (hr : tRecover d = some s) (hcr : CrashAfter (fmDT S (RSec C)) d (epochProg (tEpochs d s')) k img) :
    (tRecover img = some s ∨ tRecover img = some s') ∧
      ((epochProg (tEpochs d s')).length ≤ k → tRecover img = some s') := by
  obtain ⟨i, p, hi, hp, himg, hj⟩ := crash_epochs_gen fmDT_honest _ d k img hcr
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp [tEpochs] at hi; omega
  rcases hi' with rfl | rfl | rfl
  · have himg0 : dtCrash d p img := himg
    have hp0 : ∀ w ∈ p, w ∈ tPages d s' := fun w hw => hp w hw
    have := tInactive hp0 himg0 hr
    refine ⟨Or.inl this, fun hk => ?_⟩
    have := hj 2 (by simp [tEpochs]) (by simpa [tEpochs] using hk); omega
  · -- the pages are durable; the root block is being written (torn per sector)
    have hcr1 : dtCrash (applyW d (tPages d s')) p img := himg
    have hp1 : ∀ w ∈ p, w = (0, rootBlk (!tAct d) s'.length) := by
      intro w hw; simpa [tEpochs] using hp w hw
    have hoff : ∀ a, a ≠ 0 → img a = applyW d (tPages d s') a := fun a ha =>
      dt_frame hcr1 (fun w hw => by rw [hp1 w hw]; exact fun e => ha e.symm)
    have hd0 : applyW d (tPages d s') 0 = d 0 :=
      applyW_other _ _ _ (fun w hw => (tPages_avoid d s' w hw).1)
    have hpub := tPublished d s'
    have hnew : img 0 0 = .rt (!tAct d) s'.length → tRecover img = some s' := by
      intro h0
      rw [← hpub]
      apply tRecover_congr
      · rw [h0, upd_same]; rfl
      · intro a ha; rw [hoff a ha, upd_other _ _ _ _ ha]
    rcases hcr1 0 0 with h0 | ⟨v, hv, h0⟩
    · have hold : tRecover img = some s := by
        apply tRecover_frame _ _ hr
        · rw [h0, hd0]
        · intro i
          rw [hoff _ (slot_ne_zero _ _)]
          exact applyW_other _ _ _ (fun w hw => (tPages_avoid d s' w hw).2 i)
      refine ⟨Or.inl hold, fun hk => ?_⟩
      have := hj 2 (by simp [tEpochs]) (by simpa [tEpochs] using hk); omega
    · have hv' := hp1 _ hv
      simp only [Prod.mk.injEq] at hv'
      rw [hv'.2] at h0
      exact ⟨Or.inr (hnew h0), fun _ => hnew h0⟩
  · have hcr2 : dtCrash (durAfter d (tEpochs d s')) p img := himg
    have himg' : img = upd (applyW d (tPages d s')) 0 (rootBlk (!tAct d) s'.length) := by
      rw [dt_nil hcr2 (fun w hw => by simpa [tEpochs] using hp w hw)]; rfl
    subst himg'
    exact ⟨Or.inr (tPublished d s'), fun _ => tPublished d s'⟩

theorem dt_idle {d img : Img (TB S C)} {k : Nat} (h : CrashAfter (fmDT S (RSec C)) d [] k img) :
    img = d := by
  obtain ⟨dev, hx, hcr⟩ := h
  have := exec_nil_inv (by simpa using hx); subst this
  exact dt_nil hcr (fun w hw => hw)

/-- **cowT is an admissible backend under D_T with SA** (FS-16.4: `Correct (fmDT S _) cowT`). -/
theorem cowT_correct : Correct (fmDT S (RSec C)) (cowT (S := S) (C := C)) where
  atomic := fun d s s' k img _ hr hcr => (cowT_crash hr hcr).1
  durable := fun d s s' k img _ hr hk hcr => (cowT_crash hr hcr).2 hk
  ackIn := fun _ _ => Nat.le_refl _
  complete := by
    intro d s s' dev _ _ hx
    have := exec_epochs fmDT_honest _ d dev hx; subst this
    exact ⟨rfl, trivial, tPublished d s'⟩
  repairSafe := by
    intro d s k img hr hcr
    rw [dt_idle (d := d) (img := img) (k := k) hcr]; exact hr
  repairCompletes := by
    intro d s dev hr hx
    have := exec_nil_inv (fm := fmDT S (RSec C)) (by simpa [cowT] using hx); subst this
    exact ⟨rfl, trivial, hr⟩
  idle := fun d s k img _ hr hcr => by rw [dt_idle hcr]; exact hr

end CowT

/-! ## 4. B1: transfers between accounts held in distinct blocks -/

/-- B1's abstract state: the operation counter `c` and the balances `bs` (`r = bs.length ≥ 3`). -/
structure Acc where
  c : Int
  bs : List Int

/-- `xfer(i, j, x)`: `bal(a_i) -= x; bal(a_j) += x; c += 1`. -/
def xferB (i j : Nat) (x : Int) (bs : List Int) : List Int :=
  let b1 := bs.set i (bs.getD i 0 - x)
  b1.set j (b1.getD j 0 + x)

def xfer (i j : Nat) (x : Int) (s : Acc) : Acc := ⟨s.c + 1, xferB i j x s.bs⟩

theorem sum_set (l : List Int) (i : Nat) (v : Int) (h : i < l.length) :
    (l.set i v).sum = l.sum - l.getD i 0 + v := by
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      simp only [List.set_cons_succ, List.sum_cons, List.getD_cons_succ]
      rw [ih i (by simpa using h)]; omega

theorem xferB_sum (i j : Nat) (x : Int) (bs : List Int) (hi : i < bs.length) (hj : j < bs.length) :
    (xferB i j x bs).sum = bs.sum := by
  unfold xferB
  simp only
  rw [sum_set _ _ _ (by simpa using hj), sum_set _ _ _ hi]; omega

theorem xferB_ne (i j : Nat) (x : Int) (bs : List Int) (hij : i ≠ j) (hi : i < bs.length)
    (hx : x ≠ 0) : xferB i j x bs ≠ bs := by
  intro h
  have := congrArg (fun l => l.getD i 0) h
  simp [xferB, List.getD_eq_getElem?_getD, hij, Ne.symm hij, hi] at this
  omega

/-- **B1's arithmetic clauses**, for any recovered state in `{s0, xfer s0}`. -/
theorem b1_props (s0 t : Acc) (i j : Nat) (x : Int) (hij : i ≠ j) (hi : i < s0.bs.length)
    (hj : j < s0.bs.length) (hx : x ≠ 0) (ht : t = s0 ∨ t = xfer i j x s0) :
    t.bs.sum = s0.bs.sum ∧ (t.c = s0.c ∨ t.c = s0.c + 1) ∧
      (t.c = s0.c + 1 ↔ t.bs = (xfer i j x s0).bs) := by
  rcases ht with rfl | rfl
  · refine ⟨rfl, Or.inl rfl, ?_⟩
    constructor
    · intro h; omega
    · intro h; exact absurd h.symm (xferB_ne i j x _ hij hi hx)
  · exact ⟨xferB_sum i j x _ hi hj, Or.inr rfl, by simp [xfer]⟩

/-- **Generic B1** (any backend admissible under any failure model, FS-16.4): a crash at action `k`
of the transfer's program, any number of interrupted recoveries and a complete recovery end in
`s0` or `s1`, in `s1` once acknowledged, with B1's arithmetic clauses. `enc` is the backend's
encoding of B1's state; it must be injective. -/
theorem b1_generic {σ V : Type} {fm : FailureModel V} {M : Mechanism σ V} (hC : Correct fm M)
    (enc : Acc → σ) (henc : ∀ a b, enc a = enc b → a = b) {d img e : Img V} {s0 : Acc} {i j : Nat} {x : Int} {k : Nat} {dev : Dev V}
    (hcl : M.clean d) (hd : M.recover d = some (enc s0))
    (hcr : CrashAfter fm d (M.prog d (enc (xfer i j x s0))) k img) (hi : Interrupted fm M img e)
    (hx : Exec fm ⟨e, []⟩ (M.repair e) dev) :
    ∃ t, M.recover dev.dur = some (enc t) ∧ M.clean dev.dur ∧ (t = s0 ∨ t = xfer i j x s0) ∧
      (M.ackAt d (enc (xfer i j x s0)) ≤ k → t = xfer i j x s0) := by
  obtain ⟨hcl', hor, hack⟩ := crash_event hC hcl hd hcr hi hx
  rcases hor with h | h
  · refine ⟨s0, h, hcl', Or.inl rfl, fun hk => ?_⟩
    have h1 := hack hk; rw [h] at h1
    exact henc _ _ (Option.some.inj h1)
  · exact ⟨_, h, hcl', Or.inr rfl, fun _ => rfl⟩

/-! ### The representation on raw sector blocks: one account per block -/

/-- An Int "large enough to fill a block": every sector of the block carries it. -/
def blkOf {S : Nat} (z : Int) : TB S Int := fun _ => .dt z

/-- Block list: `c` first, then `a_1 … a_r`; page `m` is one whole block. -/
def encA {S : Nat} (s : Acc) : List (TB S Int) := (s.c :: s.bs).map blkOf

theorem blkOf_inj {S : Nat} {z z' : Int} (h : (blkOf z : TB S Int) = blkOf z') : z = z' := by
  have := congrFun h 0
  simp only [blkOf] at this
  injection this

theorem encA_inj {S : Nat} {s t : Acc} (h : (encA s : List (TB S Int)) = encA t) : s = t := by
  have hmap : ∀ l l' : List Int, (l.map blkOf : List (TB S Int)) = l'.map blkOf → l = l' := by
    intro l
    induction l with
    | nil => intro l' h; cases l' <;> simp_all
    | cons a l ih =>
      intro l' h
      cases l' with
      | nil => simp at h
      | cons b l' =>
        simp only [List.map_cons, List.cons.injEq] at h
        rw [blkOf_inj h.1, ih l' h.2]
  have := hmap _ _ h
  cases s; cases t
  simp only [List.cons.injEq] at this
  rw [this.1, this.2]

/-- **Distinct blocks.** In either slot, the counter (page 0) and the accounts (pages `1 … r`) lie
in pairwise distinct blocks, none of which is the root block 0. -/
theorem acct_blocks_distinct (b : Bool) (m m' : Nat) (h : m ≠ m') :
    slot b m ≠ slot b m' ∧ slot b m ≠ 0 := ⟨fun e => h (slot_inj b _ _ e), slot_ne_zero _ _⟩

/-- **B1 under D_T with SA (and hence under D):** every crash point, every per-sector outcome. -/
theorem b1_DT {S : Nat} {d img e : Img (TB S Int)} {s0 : Acc} {i j : Nat} {x : Int} {k : Nat}
    {dev : Dev (TB S Int)} (hij : i ≠ j) (hi : i < s0.bs.length) (hj : j < s0.bs.length) (hx : x ≠ 0)
    (hd : tRecover d = some (encA s0))
    (hcr : CrashAfter (fmDT S (RSec Int)) d (cowT.prog d (encA (xfer i j x s0))) k img)
    (hint : Interrupted (fmDT S (RSec Int)) cowT img e)
    (hrep : Exec (fmDT S (RSec Int)) ⟨e, []⟩ (cowT.repair e) dev) :
    ∃ t, tRecover dev.dur = some (encA t) ∧ (t = s0 ∨ t = xfer i j x s0) ∧
      (cowT.ackAt d (encA (xfer i j x s0)) ≤ k → t = xfer i j x s0) ∧
      t.bs.sum = s0.bs.sum ∧ (t.c = s0.c ∨ t.c = s0.c + 1) ∧
      (t.c = s0.c + 1 ↔ t.bs = (xfer i j x s0).bs) := by
  obtain ⟨t, h1, _, h2, h3⟩ := b1_generic cowT_correct encA (fun _ _ h => encA_inj h) trivial hd hcr hint hrep
  exact ⟨t, h1, h2, h3, b1_props s0 t i j x hij hi hj hx h2⟩

/-- B1 with the spec's own `cow` backend under FA-1/FA-2 (= model D at block granularity,
PA1.MediumD): the same outcomes. -/
theorem b1_D_cow {d img e : Img (CBlk Int)} {s0 : Acc} {i j : Nat} {x : Int} {k : Nat}
    {dev : Dev (CBlk Int)} (hij : i ≠ j) (hi : i < s0.bs.length) (hj : j < s0.bs.length) (hx : x ≠ 0)
    (hd : cowRecover d = some (s0.c :: s0.bs))
    (hcr : CrashAfter (fmReorder _) d (cow.prog d ((xfer i j x s0).c :: (xfer i j x s0).bs)) k img)
    (hint : Interrupted (fmReorder _) cow img e)
    (hrep : Exec (fmReorder _) ⟨e, []⟩ (cow.repair e) dev) :
    ∃ t : Acc, cowRecover dev.dur = some (t.c :: t.bs) ∧ (t = s0 ∨ t = xfer i j x s0) ∧
      t.bs.sum = s0.bs.sum ∧ (t.c = s0.c ∨ t.c = s0.c + 1) := by
  obtain ⟨t, h1, _, h2, _⟩ := b1_generic (cow_correct (fmReorder_honest _) (fmReorder_subset _))
    (fun s => s.c :: s.bs) (fun a b h => by
      cases a; cases b; simp only [List.cons.injEq] at h; rw [h.1, h.2]) trivial hd hcr hint hrep
  exact ⟨t, h1, h2, (b1_props s0 t i j x hij hi hj hx h2).1, (b1_props s0 t i j x hij hi hj hx h2).2.1⟩

#print axioms dt_not_crashSubset
#print axioms cowT_correct
#print axioms b1_DT
#print axioms b1_D_cow

end Quintessence.Validation.PB1
