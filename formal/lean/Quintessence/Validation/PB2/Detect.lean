import Quintessence.Persistence.ShadowRoot

/-!
# Stage D round 2, P-B2: a backend that detects single-block corruption, lost (stale) writes and
# misdirected writes, and never lies (except on a checksum collision, which CR excludes)

Status: **Machine-checked** (no `sorry`, `admit`, `axiom` or `native_decide`). Adds nothing to the
frozen core; it imports only the candidate-neutral persistence model. Used by
`validation/results/round2/P-B2.md`.

Mechanism `vcow ck` (a below-core backend in the sense of FS-16.4):
* blocks 0, 1, 2 hold three replicas of the root `root b g hw tags`: active slot `b`, generation `g`
  of the active pages, high-water generation `hw`, and the parent-held tags `ck x_j` of every page;
* page `j` of slot `b` sits at `pa b j ≥ 3` as `page (pa b j) g x_j`: it carries its own address and
  generation; the parent (root) carries its checksum;
* recovery takes the majority root key `(b, g, tags)` and accepts page `j` only if its address field
  is `pa b j`, its generation is `g` and `ck x_j` equals the tag;
* a commit writes the new pages with generation `hw + 1` into the inactive slot, barrier, writes the
  three root replicas, barrier, acknowledges; repair rewrites the replicas with `hw + 1`.

Results.
1. `vcow_correct`: `Correct fm (vcow ck)` under FA-1 and FA-2 (any `fm` with `HonestFlush` and
   `CrashSubset`, e.g. model D). So `vcow` is an admissible FS-16 backend.
2. B2 (faults injected into a clean durable image `d` denoting `s`; `gOf d` is its active generation):
   * `fault_root`: a fault of ANY kind on a root replica (K1–K4) leaves the recovered state exactly `s`
     (the replicas are the declared redundancy, so the correct answer is required and given);
   * `fault_one`: after any single-block replacement `upd d a v` (K1, K2, K4), a recovered state `s''`
     has the same tags as `s`, and `s'' = s` unless `v = page a (gOf d) y` (a forged page with the
     right address and generation);
   * `fault_k4` (zeroing) and `fault_k2` (stale block of another generation): deterministic, `s'' = s`;
   * `fault_k3`: a misdirected write (`a` keeps old content `o`, `a'` receives `d a`) is detected by the
     address field; the only escape is again `o = page a (gOf d) y`;
   * `fault_cr`: with `ck` injective (declared CR, adversarial K1) recovery never returns a wrong state;
   * `read_one`: the same per read (`readPage`): a read returns the true value, or fails, or (only on a
     forged page of the active generation at that address) a value with the right tag;
   * `repair_writes`: repair writes only the three replicas, with the undamaged majority key;
   * `commit_fresh`, `genInv_commit`, `genInv_repair`, `sys_inv`: in every configuration a system using
     `vcow` reaches (commits, crashes at any point, interrupted recoveries), pages sit at their own
     address and generations never repeat (every repair bumps the high-water mark), so the previous
     content of an address never carries the active generation: `k2_after_commit` and
     `k3_after_commit` make K2 and K3 deterministic (no checksum involved).
   Not modelled: block size. A root holds one tag per page; with fixed-size blocks a tree of such
   parents is needed (the argument repeats per level, informal).
3. `cow_lies_*`: the spec's own admissible backend `cow` (`cow_correct`) returns a wrong or silently
   older state under K1, K2 and K3. Admissibility (FS-16.4) does not give B2; FS-16 assumes FA-6/FA-7.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Quintessence.Validation.PB2

open Quintessence.Persistence

inductive VB (B C : Type) where
  | zero
  | root (b : Bool) (g hw : Nat) (tags : List C)
  | page (a g : Nat) (x : B)
  deriving DecidableEq

def pa (b : Bool) (j : Nat) : Nat := 2 * j + 3 + (if b then 1 else 0)

theorem pa_ge (b : Bool) (j : Nat) : 3 ≤ pa b j := by unfold pa; split <;> omega
theorem pa_inj (b : Bool) {i j : Nat} (h : pa b i = pa b j) : i = j := by
  cases b <;> simp [pa] at h <;> omega
theorem pa_ne (b : Bool) (i j : Nat) : pa b i ≠ pa (!b) j := by
  cases b <;> simp [pa] <;> omega

/-! ## Majority of three -/

def maj3 {α : Type} [DecidableEq α] (x y z : Option α) : Option α :=
  if x.isSome ∧ x = y then x else if x.isSome ∧ x = z then x else if y = z then y else none

section Maj
variable {α : Type} [DecidableEq α]

theorem maj3_two {x y z : Option α} {k : α}
    (h : (x = some k ∧ y = some k) ∨ (x = some k ∧ z = some k) ∨ (y = some k ∧ z = some k)) :
    maj3 x y z = some k := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold maj3 <;> split <;> simp_all

theorem maj3_some_two {x y z : Option α} {k : α} (h : maj3 x y z = some k) :
    (x = some k ∧ y = some k) ∨ (x = some k ∧ z = some k) ∨ (y = some k ∧ z = some k) := by
  unfold maj3 at h
  split at h
  · rename_i h1; exact Or.inl ⟨h, by rw [← h1.2]; exact h⟩
  · split at h
    · rename_i h2; exact Or.inr (Or.inl ⟨h, by rw [← h2.2]; exact h⟩)
    · split at h
      · rename_i h3; exact Or.inr (Or.inr ⟨h, by rw [← h3]; exact h⟩)
      · cases h

theorem maj3_mem {x y z : Option α} {k0 k1 : α} (hx : x = some k0 ∨ x = some k1)
    (hy : y = some k0 ∨ y = some k1) (hz : z = some k0 ∨ z = some k1) :
    maj3 x y z = some k0 ∨ maj3 x y z = some k1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first
      | exact Or.inl (maj3_two (Or.inl ⟨rfl, rfl⟩))
      | exact Or.inl (maj3_two (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      | exact Or.inl (maj3_two (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      | exact Or.inr (maj3_two (Or.inl ⟨rfl, rfl⟩))
      | exact Or.inr (maj3_two (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      | exact Or.inr (maj3_two (Or.inr (Or.inr ⟨rfl, rfl⟩)))

/-- If every replica but possibly one (`m`) has key `k`, the majority is `k`. -/
theorem maj3_but_one {f : Nat → Option α} {k : α} (m : Nat)
    (h : ∀ x, x < 3 → x ≠ m → f x = some k) : maj3 (f 0) (f 1) (f 2) = some k := by
  apply maj3_two
  by_cases h0 : m = 0
  · subst h0; exact Or.inr (Or.inr ⟨h 1 (by omega) (by omega), h 2 (by omega) (by omega)⟩)
  · by_cases h1 : m = 1
    · subst h1; exact Or.inr (Or.inl ⟨h 0 (by omega) (by omega), h 2 (by omega) (by omega)⟩)
    · exact Or.inl ⟨h 0 (by omega) (Ne.symm h0), h 1 (by omega) (Ne.symm h1)⟩

end Maj

/-! ## The mechanism -/

section Mech
variable {B C : Type} [DecidableEq B] [DecidableEq C]

def key : VB B C → Option (Bool × Nat × List C)
  | .root b g _ t => some (b, g, t)
  | _ => none

def hwv : VB B C → Nat
  | .root _ _ h _ => h
  | _ => 0

def rootK (img : Img (VB B C)) : Option (Bool × Nat × List C) :=
  maj3 (key (img 0)) (key (img 1)) (key (img 2))

def hwOf (img : Img (VB B C)) : Nat := max (hwv (img 0)) (max (hwv (img 1)) (hwv (img 2)))

variable (ck : B → C)

def readP (img : Img (VB B C)) (b : Bool) (g : Nat) : Nat → List C → Option (List B)
  | _, [] => some []
  | j, t :: ts =>
    match img (pa b j) with
    | .page a g' x =>
      if a = pa b j ∧ g' = g ∧ ck x = t then (readP img b g (j + 1) ts).map (x :: ·) else none
    | _ => none

def vRecover (img : Img (VB B C)) : Option (List B) :=
  match rootK img with
  | some (b, g, t) => readP ck img b g 0 t
  | none => none

def pw (b : Bool) (g : Nat) : Nat → List B → List (Nat × VB B C)
  | _, [] => []
  | j, x :: xs => (pa b j, .page (pa b j) g x) :: pw b g (j + 1) xs

def rootW (r : VB B C) : List (Nat × VB B C) := [(0, r), (1, r), (2, r)]

def actB (d : Img (VB B C)) : Bool :=
  match rootK d with
  | some (b, _, _) => b
  | none => false

def newRoot (d : Img (VB B C)) (s' : List B) : VB B C :=
  .root (!actB d) (hwOf d + 1) (hwOf d + 1) (s'.map ck)

def vEpochs (d : Img (VB B C)) (s' : List B) : List (List (Nat × VB B C)) :=
  [pw (!actB d) (hwOf d + 1) 0 s', rootW (newRoot ck d s')]

def repRoot (e : Img (VB B C)) : Option (VB B C) :=
  match rootK e with
  | some (b, g, t) => some (.root b g (hwOf e + 1) t)
  | none => none

def vRepairW (e : Img (VB B C)) : List (List (Nat × VB B C)) :=
  match repRoot e with
  | some r => [rootW r]
  | none => []

def vClean (d : Img (VB B C)) : Prop := d 0 = d 1 ∧ d 1 = d 2

/-- **The detecting backend.** -/
def vcow : Mechanism (List B) (VB B C) where
  recover := vRecover ck
  clean := vClean
  prog d s' := epochProg (vEpochs ck d s')
  ackAt d s' := (epochProg (vEpochs ck d s')).length
  repair e := epochProg (vRepairW e)

/-! ### Reading -/

theorem readP_congr {img img' : Img (VB B C)} {b : Bool} {g : Nat}
    (h : ∀ i, img (pa b i) = img' (pa b i)) :
    ∀ t j, readP ck img b g j t = readP ck img' b g j t := by
  intro t
  induction t with
  | nil => intro j; rfl
  | cons x ts ih => intro j; simp only [readP, h j, ih (j + 1)]

theorem readP_cons_some {img : Img (VB B C)} {b : Bool} {g j : Nat} {t : C} {ts : List C}
    {xs : List B} (h : readP ck img b g j (t :: ts) = some xs) :
    ∃ x ys, img (pa b j) = .page (pa b j) g x ∧ ck x = t ∧ readP ck img b g (j + 1) ts = some ys ∧
      xs = x :: ys := by
  simp only [readP] at h
  split at h
  · rename_i a g' x hpg
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      cases e : readP ck img b g' (j + 1) ts with
      | none => rw [e] at h; simp at h
      | some ys =>
        rw [e] at h
        simp only [Option.map_some, Option.some.injEq] at h
        exact ⟨x, ys, hpg, rfl, rfl, h.symm⟩
    · simp at h
  · simp at h

theorem readP_tags {img : Img (VB B C)} {b : Bool} {g : Nat} :
    ∀ t j xs, readP ck img b g j t = some xs → xs.map ck = t := by
  intro t
  induction t with
  | nil => intro j xs h; simp [readP] at h; subst h; rfl
  | cons tg ts ih =>
    intro j xs h
    obtain ⟨x, ys, _, hx, hr, rfl⟩ := readP_cons_some ck h
    simp [hx, ih (j + 1) ys hr]

/-- **Two successful reads differ only where the image differs by a block that passes the check.** -/
theorem readP_diff {img img' : Img (VB B C)} {b : Bool} {g : Nat} :
    ∀ t j xs ys, readP ck img b g j t = some xs → readP ck img' b g j t = some ys →
      xs = ys ∨ ∃ i y, img' (pa b i) ≠ img (pa b i) ∧ img' (pa b i) = .page (pa b i) g y := by
  intro t
  induction t with
  | nil => intro j xs ys h1 h2; simp [readP] at h1 h2; subst h1; subst h2; exact Or.inl rfl
  | cons tg ts ih =>
    intro j xs ys h1 h2
    obtain ⟨x, xs', hx, _, hr, rfl⟩ := readP_cons_some ck h1
    obtain ⟨y, ys', hy, _, hr', rfl⟩ := readP_cons_some ck h2
    by_cases he : img' (pa b j) = img (pa b j)
    · rw [he, hx] at hy
      injection hy with _ _ hxy
      subst hxy
      rcases ih (j + 1) xs' ys' hr hr' with e | e
      · exact Or.inl (by rw [e])
      · exact Or.inr e
    · exact Or.inr ⟨j, y, he, hy⟩

theorem mem_pw {b : Bool} {g : Nat} :
    ∀ (xs : List B) (j : Nat) (w : Nat × VB B C), w ∈ pw b g j xs →
      ∃ i x, j ≤ i ∧ w = (pa b i, .page (pa b i) g x) := by
  intro xs
  induction xs with
  | nil => intro j w h; simp [pw] at h
  | cons x xs ih =>
    intro j w h
    simp only [pw, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨j, x, Nat.le_refl _, rfl⟩
    · obtain ⟨i, y, hi, rfl⟩ := ih (j + 1) w h
      exact ⟨i, y, by omega, rfl⟩

theorem readP_pw {b : Bool} {g : Nat} :
    ∀ (xs : List B) (d : Img (VB B C)) (j : Nat),
      readP ck (applyW d (pw b g j xs)) b g j (xs.map ck) = some xs := by
  intro xs
  induction xs with
  | nil => intro d j; rfl
  | cons x xs ih =>
    intro d j
    have hval : applyW (upd d (pa b j) (.page (pa b j) g x)) (pw b g (j + 1) xs) (pa b j) =
        .page (pa b j) g x := by
      rw [applyW_other]
      · exact upd_same _ _ _
      · intro w hw
        obtain ⟨i, y, hi, rfl⟩ := mem_pw xs (j + 1) w hw
        intro e; have := pa_inj b e; omega
    simp only [pw, applyW, List.map_cons, readP]
    rw [hval]
    simp only [true_and, ite_true]
    rw [ih]
    rfl

/-! ### Images, roots, frames -/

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

theorem rootW_at (e : Img (VB B C)) (r : VB B C) {x : Nat} (hx : x < 3) : applyW e (rootW r) x = r := by
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;> simp [rootW, applyW, upd]

theorem rootW_off (e : Img (VB B C)) (r : VB B C) {x : Nat} (hx : 3 ≤ x) :
    applyW e (rootW r) x = e x := by
  have h0 : x ≠ 0 := by omega
  have h1 : x ≠ 1 := by omega
  have h2 : x ≠ 2 := by omega
  simp [rootW, applyW, upd, h0, h1, h2]

theorem mem_rootW {r : VB B C} {w : Nat × VB B C} (h : w ∈ rootW r) : w.1 < 3 ∧ w.2 = r := by
  simp only [rootW, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp

theorem rootK_congr {img e : Img (VB B C)} (h : ∀ x, x < 3 → img x = e x) : rootK img = rootK e := by
  unfold rootK; rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]

theorem vRecover_of_rootK {img : Img (VB B C)} {b : Bool} {g : Nat} {t : List C}
    (h : rootK img = some (b, g, t)) : vRecover ck img = readP ck img b g 0 t := by
  unfold vRecover; rw [h]

theorem rootK_of_recover {img : Img (VB B C)} {s : List B} (h : vRecover ck img = some s) :
    ∃ b g t, rootK img = some (b, g, t) := by
  unfold vRecover at h
  split at h
  · rename_i b g t e; exact ⟨b, g, t, e⟩
  · simp at h

/-- Recovery depends only on the majority root key and the pages it names. -/
theorem vRecover_frame {img d : Img (VB B C)} {b : Bool} {g : Nat} {t : List C}
    (hk : rootK img = some (b, g, t)) (hd : rootK d = some (b, g, t))
    (hp : ∀ i, img (pa b i) = d (pa b i)) : vRecover ck img = vRecover ck d := by
  rw [vRecover_of_rootK ck hk, vRecover_of_rootK ck hd, readP_congr ck hp]

theorem clean_rootK {d : Img (VB B C)} (hc : vClean d) {k : Bool × Nat × List C}
    (h : rootK d = some k) : ∀ x, x < 3 → key (d x) = some k := by
  obtain ⟨h01, h12⟩ := hc
  unfold rootK at h
  rw [← h12, ← h01] at h
  have hk : key (d 0) = some k := by
    unfold maj3 at h
    repeat' split at h
    all_goals first | exact h | cases h | (exfalso; simp_all)
  intro x hx
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
  · exact hk
  · rw [← h01]; exact hk
  · rw [← h12, ← h01]; exact hk

theorem rootK_all {img : Img (VB B C)} {k : Bool × Nat × List C}
    (h : ∀ x, x < 3 → key (img x) = some k) : rootK img = some k :=
  maj3_but_one (f := fun x => key (img x)) 3 (fun x hx _ => h x hx)

/-! ### Crash anatomy and the storage contract -/

theorem actB_of {d : Img (VB B C)} {b : Bool} {g : Nat} {t : List C} (h : rootK d = some (b, g, t)) :
    actB d = b := by unfold actB; rw [h]

theorem newRoot_key (d : Img (VB B C)) (s' : List B) :
    key (newRoot ck d s') = some (!actB d, hwOf d + 1, s'.map ck) := rfl

/-- The image after both epochs of a commit. -/
def pubImg (d : Img (VB B C)) (s' : List B) : Img (VB B C) :=
  applyW (applyW d (pw (!actB d) (hwOf d + 1) 0 s')) (rootW (newRoot ck d s'))

theorem rootW_clean (e : Img (VB B C)) (r : VB B C) : vClean (applyW e (rootW r)) :=
  ⟨by rw [rootW_at (x := 0) _ _ (by omega), rootW_at (x := 1) _ _ (by omega)],
   by rw [rootW_at (x := 1) _ _ (by omega), rootW_at (x := 2) _ _ (by omega)]⟩

theorem pubImg_rootK (d : Img (VB B C)) (s' : List B) :
    rootK (pubImg ck d s') = some (!actB d, hwOf d + 1, s'.map ck) :=
  rootK_all (fun x hx => by unfold pubImg; rw [rootW_at _ _ hx]; rfl)

/-- After both epochs: the new state, cleanly. -/
theorem published (d : Img (VB B C)) (s' : List B) :
    vClean (pubImg ck d s') ∧ vRecover ck (pubImg ck d s') = some s' := by
  have hk := pubImg_rootK ck d s'
  refine ⟨rootW_clean _ _, ?_⟩
  · rw [vRecover_of_rootK ck hk]
    unfold pubImg
    rw [readP_congr ck (img' := applyW d (pw (!actB d) (hwOf d + 1) 0 s'))
      (fun i => rootW_off _ _ (pa_ge _ _))]
    exact readP_pw ck s' d 0

theorem vcow_crash {fm : FailureModel (VB B C)} (hf : HonestFlush fm) (hc : CrashSubset fm)
    {d img : Img (VB B C)} {s s' : List B} {k : Nat} (hcl : vClean d)
    (hr : vRecover ck d = some s) (hcr : CrashAfter fm d (epochProg (vEpochs ck d s')) k img) :
    (vRecover ck img = some s ∨ vRecover ck img = some s') ∧
      ((epochProg (vEpochs ck d s')).length ≤ k → vRecover ck img = some s') := by
  obtain ⟨b, g, t, hk⟩ := rootK_of_recover ck hr
  have hb := actB_of hk
  have hkd := clean_rootK hcl hk
  obtain ⟨i, sv, hi, hsv, himg, hj⟩ := crash_epochs hf hc _ d k img hcr
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp [vEpochs] at hi; omega
  have hpub := published ck d s'
  rcases hi' with rfl | rfl | rfl
  · -- pages being written into the inactive slot
    have hsv' : ∀ w ∈ sv, w ∈ pw (!actB d) (hwOf d + 1) 0 s' := fun w hw => by
      simpa [vEpochs] using hsv w hw
    have himg' : img = applyW d sv := himg
    have hoff : ∀ x, (x < 3 ∨ ∃ i, x = pa b i) → img x = d x := by
      intro x hx; rw [himg']
      apply applyW_other; intro w hw
      obtain ⟨i', y, _, rfl⟩ := mem_pw s' 0 w (hsv' w hw)
      rcases hx with hx | ⟨i2, rfl⟩
      · have := pa_ge (!actB d) i'; dsimp only; omega
      · rw [hb]; intro e; exact pa_ne b i2 i' e.symm
    have hk' : rootK img = some (b, g, t) := by
      rw [rootK_congr (fun x hx => hoff x (Or.inl hx))]; exact hk
    have hold : vRecover ck img = some s := by
      rw [vRecover_frame ck hk' hk (fun i => hoff _ (Or.inr ⟨i, rfl⟩))]; exact hr
    refine ⟨Or.inl hold, fun hkk => ?_⟩
    have := hj 2 (by simp [vEpochs]) (by simpa [vEpochs] using hkk); omega
  · -- the replicas are being written
    let d1 := applyW d (pw (!actB d) (hwOf d + 1) 0 s')
    have hsv' : ∀ w ∈ sv, w ∈ rootW (newRoot ck d s') := fun w hw => by
      simpa [vEpochs] using hsv w hw
    have himg' : img = applyW d1 sv := himg
    have hd1 : ∀ x, x < 3 → d1 x = d x := fun x hx =>
      applyW_other _ _ _ (fun w hw => by
        obtain ⟨i', y, _, rfl⟩ := mem_pw s' 0 w hw
        have := pa_ge (!actB d) i'; dsimp only; omega)
    have hpage : ∀ x, 3 ≤ x → img x = d1 x := fun x hx => by
      rw [himg']; exact applyW_other _ _ _ (fun w hw => by have := (mem_rootW (hsv' w hw)).1; omega)
    have hrep : ∀ x, x < 3 → img x = d x ∨ img x = newRoot ck d s' := by
      intro x hx
      rcases applyW_cases' d1 sv x with e | e
      · left; rw [himg', e, hd1 x hx]
      · right; rw [himg']; exact (mem_rootW (hsv' _ e)).2
    have hkey : ∀ x, x < 3 → key (img x) = some (b, g, t) ∨
        key (img x) = some (!actB d, hwOf d + 1, s'.map ck) := by
      intro x hx
      rcases hrep x hx with e | e
      · left; rw [e]; exact hkd x hx
      · right; rw [e]; rfl
    have hnew : rootK img = some (!actB d, hwOf d + 1, s'.map ck) → vRecover ck img = some s' := by
      intro hk2
      rw [← hpub.2]
      apply vRecover_frame ck hk2 (pubImg_rootK ck d s')
      intro i
      unfold pubImg
      rw [hpage _ (pa_ge _ _), rootW_off _ _ (pa_ge _ _)]
    rcases maj3_mem (hkey 0 (by omega)) (hkey 1 (by omega)) (hkey 2 (by omega)) with e | e
    · have hold : vRecover ck img = some s := by
        rw [vRecover_frame ck e hk (fun i => by
          rw [hpage _ (pa_ge _ _)]
          exact applyW_other _ _ _ (fun w hw => by
            obtain ⟨i', y, _, rfl⟩ := mem_pw s' 0 w hw
            rw [hb]; exact fun h => pa_ne b i i' h.symm))]
        exact hr
      refine ⟨Or.inl hold, fun hkk => ?_⟩
      have := hj 2 (by simp [vEpochs]) (by simpa [vEpochs] using hkk); omega
    · exact ⟨Or.inr (hnew e), fun _ => hnew e⟩
  · have himg' : img = pubImg ck d s' := by
      have h0 : img = applyW (durAfter d (vEpochs ck d s')) sv := himg
      rw [h0, applyW_nil_of_sub _ _ (fun w hw => by simpa [vEpochs] using hsv w hw)]; rfl
    rw [himg']
    exact ⟨Or.inr hpub.2, fun _ => hpub.2⟩

/-- Repair from an image with root key `k`: replicas hold old values or the repair root. -/
theorem repair_img {img e : Img (VB B C)} {r : VB B C} {b : Bool} {g : Nat} {t : List C}
    (hk : rootK e = some (b, g, t)) (hr : key r = some (b, g, t))
    (hx : ∀ x, x < 3 → img x = e x ∨ img x = r) (hp : ∀ x, 3 ≤ x → img x = e x) :
    rootK img = some (b, g, t) ∧ vRecover ck img = vRecover ck e := by
  have hkey : ∀ x, x < 3 → key (e x) = some (b, g, t) → key (img x) = some (b, g, t) := by
    intro x hlt h
    rcases hx x hlt with e' | e'
    · rw [e']; exact h
    · rw [e']; exact hr
  have h2 := maj3_some_two hk
  have hk' : rootK img = some (b, g, t) := by
    unfold rootK
    apply maj3_two
    rcases h2 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl ⟨hkey 0 (by omega) h0, hkey 1 (by omega) h1⟩
    · exact Or.inr (Or.inl ⟨hkey 0 (by omega) h0, hkey 2 (by omega) h1⟩)
    · exact Or.inr (Or.inr ⟨hkey 1 (by omega) h0, hkey 2 (by omega) h1⟩)
  exact ⟨hk', vRecover_frame ck hk' hk (fun i => hp _ (pa_ge _ _))⟩

theorem repRoot_of {e : Img (VB B C)} {b : Bool} {g : Nat} {t : List C}
    (hk : rootK e = some (b, g, t)) : repRoot e = some (.root b g (hwOf e + 1) t) := by
  unfold repRoot; rw [hk]

/-- **`vcow` is an admissible backend under FA-1 and FA-2.** -/
theorem vcow_correct {fm : FailureModel (VB B C)} (hf : HonestFlush fm) (hc : CrashSubset fm) :
    Correct fm (vcow ck) where
  atomic := fun d s s' k img hcl hr hcr => (vcow_crash ck hf hc hcl hr hcr).1
  durable := fun d s s' k img hcl hr hk hcr => (vcow_crash ck hf hc hcl hr hcr).2 hk
  ackIn := fun _ _ => Nat.le_refl _
  complete := by
    intro d s s' dev _ _ hx
    have := exec_epochs hf _ d dev hx; subst this
    exact ⟨rfl, (published ck d s').1, (published ck d s').2⟩
  repairSafe := by
    intro e s k img hr hcr
    obtain ⟨b, g, t, hk⟩ := rootK_of_recover ck hr
    have hrr := repRoot_of hk
    have hprog : (vcow ck).repair e = epochProg [rootW (.root b g (hwOf e + 1) t)] := by
      show epochProg (vRepairW e) = _
      unfold vRepairW; rw [hrr]
    rw [hprog] at hcr
    obtain ⟨i, sv, hi, hsv, himg, _⟩ := crash_epochs hf hc _ e k img hcr
    have hi' : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases hi' with rfl | rfl
    · have himg' : img = applyW e sv := himg
      have hsv' : ∀ w ∈ sv, w ∈ rootW (VB.root b g (hwOf e + 1) t) := fun w hw => by
        simpa using hsv w hw
      have := repair_img ck hk (img := img) (r := .root b g (hwOf e + 1) t) rfl
        (fun x hx => by
          rcases applyW_cases' e sv x with h | h
          · left; rw [himg', h]
          · right; rw [himg']; exact (mem_rootW (hsv' _ h)).2)
        (fun x hx => by
          rw [himg']; exact applyW_other _ _ _ (fun w hw => by
            have := (mem_rootW (hsv' w hw)).1; omega))
      show vRecover ck _ = some s
      rw [this.2]; exact hr
    · have himg' : img = applyW e (rootW (.root b g (hwOf e + 1) t)) := by
        have h0 : img = applyW (durAfter e [rootW (.root b g (hwOf e + 1) t)]) sv := himg
        rw [h0, applyW_nil_of_sub _ _ (fun w hw => by simpa using hsv w hw)]; rfl
      have := repair_img ck hk (img := img) (r := .root b g (hwOf e + 1) t) rfl
        (fun x hx => Or.inr (by rw [himg', rootW_at _ _ hx]))
        (fun x hx => by rw [himg', rootW_off _ _ hx])
      show vRecover ck _ = some s
      rw [this.2]; exact hr
  repairCompletes := by
    intro e s dev hr hx
    obtain ⟨b, g, t, hk⟩ := rootK_of_recover ck hr
    have hrr := repRoot_of hk
    have hprog : (vcow ck).repair e = epochProg [rootW (.root b g (hwOf e + 1) t)] := by
      show epochProg (vRepairW e) = _
      unfold vRepairW; rw [hrr]
    rw [hprog] at hx
    have := exec_epochs hf _ e dev hx; subst this
    have := repair_img ck hk (img := durAfter e [rootW (.root b g (hwOf e + 1) t)])
      (r := .root b g (hwOf e + 1) t) rfl
      (fun x hx => Or.inr (rootW_at _ _ hx)) (fun x hx => rootW_off _ _ hx)
    exact ⟨rfl, rootW_clean e _, by show vRecover ck _ = some s; rw [this.2]; exact hr⟩
  idle := idleSafe_of_subset _ hc

/-- Repair never writes a data block, and writes the replicas only with the undamaged majority key. -/
theorem repair_writes (e : Img (VB B C)) :
    ∀ es ∈ vRepairW e, ∀ w ∈ es, w.1 < 3 ∧ ∃ b g t h, rootK e = some (b, g, t) ∧ w.2 = .root b g h t := by
  intro es hes w hw
  unfold vRepairW repRoot at hes
  cases hk : rootK e with
  | none => simp [hk] at hes
  | some k =>
    obtain ⟨b, g, t⟩ := k
    simp only [hk, List.mem_cons, List.mem_nil_iff, or_false] at hes
    subst hes
    exact ⟨(mem_rootW hw).1, b, g, t, _, rfl, (mem_rootW hw).2⟩

/-! ## B2: single-block faults on a clean durable image -/

/-- Generation of the active pages. -/
def gOf (d : Img (VB B C)) : Nat :=
  match rootK d with
  | some (_, g, _) => g
  | none => 0

theorem gOf_of {d : Img (VB B C)} {b : Bool} {g : Nat} {t : List C} (h : rootK d = some (b, g, t)) :
    gOf d = g := by unfold gOf; rw [h]

/-- Pages always sit at their own address. -/
def AddrInv (d : Img (VB B C)) : Prop := ∀ x a g y, d x = .page a g y → a = x

/-- One faulty replica (or any fault elsewhere) leaves the majority root key unchanged. -/
theorem fault_rootK {d : Img (VB B C)} (hc : vClean d) {k : Bool × Nat × List C} (hk : rootK d = some k)
    (a : Nat) (v : VB B C) : rootK (upd d a v) = some k := by
  have hkd := clean_rootK hc hk
  exact maj3_but_one (f := fun x => key (upd d a v x)) a (fun x hx hxa => by
    simp [upd, hxa]; exact hkd x hx)

theorem fault_rootK3 {d : Img (VB B C)} (hc : vClean d) {k : Bool × Nat × List C} (hk : rootK d = some k)
    {a a' : Nat} (haa : a ≠ a') (o : VB B C) : rootK (upd (upd d a o) a' (d a)) = some k := by
  have hkd := clean_rootK hc hk
  by_cases ha : a < 3
  · exact maj3_but_one (f := fun x => key (upd (upd d a o) a' (d a) x)) a (fun x hx hxa => by
      show key (upd (upd d a o) a' (d a) x) = some k
      by_cases h1 : x = a'
      · have : upd (upd d a o) a' (d a) x = d a := by simp [upd, h1]
        rw [this]; exact hkd a ha
      · have : upd (upd d a o) a' (d a) x = d x := by simp [upd, h1, hxa]
        rw [this]; exact hkd x hx)
  · exact maj3_but_one (f := fun x => key (upd (upd d a o) a' (d a) x)) a' (fun x hx hxa => by
      have hxa2 : x ≠ a := by omega
      simp [upd, hxa, hxa2]; exact hkd x hx)

/-- **Faults on root replicas (declared redundancy): the correct state, for every fault kind.** -/
theorem fault_root {d : Img (VB B C)} {s : List B} (hc : vClean d) (hr : vRecover ck d = some s)
    {a : Nat} (ha : a < 3) (v : VB B C) : vRecover ck (upd d a v) = some s := by
  obtain ⟨b, g, t, hk⟩ := rootK_of_recover ck hr
  rw [vRecover_frame ck (fault_rootK hc hk a v) hk (fun i => by
    have := pa_ge b i; simp only [upd]; split <;> first | omega | rfl)]
  exact hr

/-- **Any single-block fault (K1, K2, K4):** a recovered state has the right tags, and differs from
the true one only if the faulty block is a page with the right address and the active generation. -/
theorem fault_one {d : Img (VB B C)} {s s'' : List B} (hc : vClean d) (hr : vRecover ck d = some s)
    (a : Nat) (v : VB B C) (h : vRecover ck (upd d a v) = some s'') :
    s''.map ck = s.map ck ∧ (s'' = s ∨ ∃ y, v = .page a (gOf d) y) := by
  obtain ⟨b, g, t, hk⟩ := rootK_of_recover ck hr
  have hk' := fault_rootK hc hk a v
  rw [vRecover_of_rootK ck hk] at hr
  rw [vRecover_of_rootK ck hk'] at h
  refine ⟨by rw [readP_tags ck t 0 s'' h, readP_tags ck t 0 s hr], ?_⟩
  rcases readP_diff ck t 0 s s'' hr h with e | ⟨i, y, hne, hpg⟩
  · exact Or.inl e.symm
  · right
    have hia : pa b i = a := by
      by_cases hn : pa b i = a
      · exact hn
      · exact absurd (by simp [upd, hn]) hne
    refine ⟨y, ?_⟩
    rw [gOf_of hk]
    rw [hia] at hpg
    simpa [upd] using hpg

/-- K4 (zeroing): deterministic. -/
theorem fault_k4 {d : Img (VB B C)} {s s'' : List B} (hc : vClean d) (hr : vRecover ck d = some s)
    (a : Nat) (h : vRecover ck (upd d a .zero) = some s'') : s'' = s := by
  rcases (fault_one ck hc hr a .zero h).2 with e | ⟨y, hy⟩
  · exact e
  · cases hy

/-- K2 (stale block): deterministic whenever the stale content is not a page of the active
generation at that address (guaranteed by `commit_fresh`). -/
theorem fault_k2 {d : Img (VB B C)} {s s'' : List B} (hc : vClean d) (hr : vRecover ck d = some s)
    (a : Nat) (o : VB B C) (ho : ∀ y, o ≠ .page a (gOf d) y)
    (h : vRecover ck (upd d a o) = some s'') : s'' = s := by
  rcases (fault_one ck hc hr a o h).2 with e | ⟨y, hy⟩
  · exact e
  · exact absurd hy (ho y)

theorem map_inj_of {f : B → C} (hf : ∀ x y, f x = f y → x = y) :
    ∀ l l' : List B, l.map f = l'.map f → l = l' := by
  intro l
  induction l with
  | nil => intro l' h; cases l' <;> simp_all
  | cons x l ih =>
    intro l' h
    cases l' with
    | nil => simp at h
    | cons y l' =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hf _ _ h.1, ih l' h.2]

/-- K1 under declared CR (adversarial corruption): recovery never returns a wrong state. -/
theorem fault_cr {d : Img (VB B C)} {s s'' : List B} (hcr : ∀ x y, ck x = ck y → x = y)
    (hc : vClean d) (hr : vRecover ck d = some s) (a : Nat) (v : VB B C)
    (h : vRecover ck (upd d a v) = some s'') : s'' = s :=
  map_inj_of hcr _ _ (fault_one ck hc hr a v h).1

/-- **K3 (misdirected write):** the write meant for `a` landed at `a'`; `a` keeps old content `o`. -/
theorem fault_k3 {d : Img (VB B C)} {s s'' : List B} (hc : vClean d) (hr : vRecover ck d = some s)
    (hA : AddrInv d) {a a' : Nat} (haa : a ≠ a') (o : VB B C)
    (h : vRecover ck (upd (upd d a o) a' (d a)) = some s'') :
    s''.map ck = s.map ck ∧ (s'' = s ∨ ∃ y, o = .page a (gOf d) y) := by
  obtain ⟨b, g, t, hk⟩ := rootK_of_recover ck hr
  have hk' := fault_rootK3 hc hk haa o
  rw [vRecover_of_rootK ck hk] at hr
  rw [vRecover_of_rootK ck hk'] at h
  refine ⟨by rw [readP_tags ck t 0 s'' h, readP_tags ck t 0 s hr], ?_⟩
  rcases readP_diff ck t 0 s s'' hr h with e | ⟨i, y, hne, hpg⟩
  · exact Or.inl e.symm
  · right
    rw [gOf_of hk]
    by_cases h1 : pa b i = a'
    · -- the misdirected block: it carries address `a ≠ a'`
      exfalso
      rw [h1] at hpg
      simp [upd] at hpg
      exact haa (hA a _ _ _ hpg).symm
    · by_cases h2 : pa b i = a
      · refine ⟨y, ?_⟩
        rw [h2] at hpg
        simpa [upd, haa] using hpg
      · exact absurd (by simp [upd, h1, h2]) hne

/-! ### Per read -/

theorem readP_at {img : Img (VB B C)} {b : Bool} {g : Nat} :
    ∀ t j xs, readP ck img b g j t = some xs → ∀ i y, xs[i]? = some y →
      img (pa b (j + i)) = .page (pa b (j + i)) g y := by
  intro t
  induction t with
  | nil => intro j xs h i y hy; simp [readP] at h; subst h; simp at hy
  | cons tg ts ih =>
    intro j xs h i y hy
    obtain ⟨x, ys, hx, _, hr, rfl⟩ := readP_cons_some ck h
    cases i with
    | zero => simp at hy; subst hy; simpa using hx
    | succ i =>
      have e : j + (i + 1) = (j + 1) + i := by omega
      rw [e]; exact ih (j + 1) ys hr i y (by simpa using hy)

/-- Read page `j` of the current state, or fail. -/
def readPage (img : Img (VB B C)) (j : Nat) : Option B :=
  match rootK img with
  | some (b, g, t) =>
    match t[j]?, img (pa b j) with
    | some tg, .page a g' x => if a = pa b j ∧ g' = g ∧ ck x = tg then some x else none
    | _, _ => none
  | none => none

theorem readPage_sound {img : Img (VB B C)} {b : Bool} {g : Nat} {t : List C} {j : Nat} {x : B}
    (hk : rootK img = some (b, g, t)) (h : readPage ck img j = some x) :
    img (pa b j) = .page (pa b j) g x ∧ t[j]? = some (ck x) := by
  unfold readPage at h
  rw [hk] at h
  simp only at h
  split at h
  · rename_i tg a g' y htg hpg
    split at h
    · rename_i hcnd
      obtain ⟨rfl, rfl, rfl⟩ := hcnd
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨hpg, htg⟩
    · simp at h
  · simp at h

/-- **Per read, any single-block fault:** a read returns a value with the right tag; it is the
true value unless the faulty block is a forged page of the active generation at that address. -/
theorem read_one {d : Img (VB B C)} {s : List B} (hc : vClean d) (hr : vRecover ck d = some s)
    (a : Nat) (v : VB B C) {j : Nat} {x : B} (h : readPage ck (upd d a v) j = some x) :
    (∃ x0, s[j]? = some x0 ∧ ck x = ck x0) ∧ (s[j]? = some x ∨ ∃ y, v = .page a (gOf d) y) := by
  obtain ⟨b, g, t, hk⟩ := rootK_of_recover ck hr
  have hk' := fault_rootK hc hk a v
  obtain ⟨hpg, htg⟩ := readPage_sound ck hk' h
  have hr' := hr
  rw [vRecover_of_rootK ck hk] at hr'
  have htags := readP_tags ck t 0 s hr'
  have hsj : ∃ x0, s[j]? = some x0 ∧ ck x0 = ck x := by
    rw [← htags, List.getElem?_map] at htg
    cases e : s[j]? with
    | none => rw [e] at htg; simp at htg
    | some x0 => rw [e] at htg; simp at htg; exact ⟨x0, rfl, htg⟩
  obtain ⟨x0, hx0, hck⟩ := hsj
  refine ⟨⟨x0, hx0, hck.symm⟩, ?_⟩
  by_cases hia : pa b j = a
  · right; refine ⟨x, ?_⟩
    rw [gOf_of hk]
    rw [hia] at hpg
    simpa [upd] using hpg
  · left
    have hdj : d (pa b j) = .page (pa b j) g x := by simpa [upd, hia] using hpg
    have h0 := readP_at ck t 0 s hr' j x0 hx0
    rw [Nat.zero_add, hdj] at h0
    injection h0 with _ _ hxx
    rw [hx0, hxx]

/-! ### Freshness of generations (K2 determinism) -/

/-- Every page on the medium has a generation at most the high-water mark. -/
def GenInv (d : Img (VB B C)) : Prop := ∀ x a g y, d x = .page a g y → g ≤ hwOf d

/-- **A commit's pages carry a generation no earlier image carried.** So the previous content of any
address it writes is never a page of the new active generation. -/
theorem commit_fresh {d : Img (VB B C)} (hG : GenInv d) (s' : List B) :
    gOf (pubImg ck d s') = hwOf d + 1 ∧ ∀ x a y, d x ≠ .page a (hwOf d + 1) y :=
  ⟨gOf_of (pubImg_rootK ck d s'), fun x a y h => by have := hG x a _ y h; omega⟩

theorem hwOf_root (e : Img (VB B C)) (r : VB B C) : hwOf (applyW e (rootW r)) = hwv r := by
  unfold hwOf
  rw [rootW_at (x := 0) _ _ (by omega), rootW_at (x := 1) _ _ (by omega),
    rootW_at (x := 2) _ _ (by omega)]
  simp

/-- `GenInv` holds after every completed commit. -/
theorem genInv_commit {d : Img (VB B C)} (hG : GenInv d) (s' : List B) :
    GenInv (pubImg ck d s') := by
  intro x a g y h
  unfold pubImg at h ⊢
  rw [hwOf_root]
  show g ≤ hwOf d + 1
  by_cases hx : x < 3
  · rw [rootW_at _ _ hx] at h; cases h
  · rw [rootW_off _ _ (by omega)] at h
    rcases applyW_cases' d (pw (!actB d) (hwOf d + 1) 0 s') x with e | e
    · rw [e] at h; have := hG x a g y h; omega
    · obtain ⟨i, z, _, hw⟩ := mem_pw s' 0 _ e
      simp only [Prod.mk.injEq] at hw
      rw [h] at hw
      injection hw.2 with _ hg _
      omega

/-- After a complete repair, generations are again bounded by the bumped high-water mark, provided
they were bounded by one more than the high-water mark before (the case after any crash). -/
theorem genInv_repair {e : Img (VB B C)} {b : Bool} {g : Nat} {t : List C}
    (hG : ∀ x a g' y, e x = .page a g' y → g' ≤ hwOf e + 1) :
    GenInv (applyW e (rootW (.root b g (hwOf e + 1) t))) := by
  intro x a g' y h
  rw [hwOf_root]
  show g' ≤ hwOf e + 1
  by_cases hx : x < 3
  · rw [rootW_at _ _ hx] at h; cases h
  · rw [rootW_off _ _ (by omega)] at h; exact hG x a g' y h


/-! ### System-level invariants: generations never repeat, pages sit at their own address -/

theorem durAfter_vals {V : Type} : ∀ (es : List (List (Nat × V))) (d : Img V) (x : Nat),
    durAfter d es x = d x ∨ ∃ e ∈ es, (x, durAfter d es x) ∈ e := by
  intro es
  induction es with
  | nil => intro d x; exact Or.inl rfl
  | cons e es ih =>
    intro d x
    show durAfter (applyW d e) es x = d x ∨ ∃ e' ∈ e :: es, (x, durAfter (applyW d e) es x) ∈ e'
    rcases ih (applyW d e) x with h | ⟨e', he', hm⟩
    · rw [h]
      rcases applyW_cases' d e x with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨e, List.mem_cons_self, h2⟩
    · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hm⟩

/-- Every block of a crash image is its old content or the value of some issued write. -/
theorem crash_vals {V : Type} {fm : FailureModel V} (hf : HonestFlush fm) (hc : CrashSubset fm)
    {es : List (List (Nat × V))} {d img : Img V} {k : Nat}
    (h : CrashAfter fm d (epochProg es) k img) (x : Nat) :
    img x = d x ∨ ∃ e ∈ es, (x, img x) ∈ e := by
  obtain ⟨i, sv, _, hsv, himg, _⟩ := crash_epochs hf hc es d k img h
  subst himg
  rcases applyW_cases' (durAfter d (es.take i)) sv x with h1 | h1
  · rw [h1]
    rcases durAfter_vals (es.take i) d x with h2 | ⟨e, he, hm⟩
    · exact Or.inl h2
    · exact Or.inr ⟨e, List.mem_of_mem_take he, hm⟩
  · right
    have h3 := hsv _ h1
    cases hdrop : es.drop i with
    | nil => rw [hdrop] at h3; simp at h3
    | cons e rest =>
      rw [hdrop] at h3
      exact ⟨e, List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self), h3⟩

/-- A write that puts a page only at the page's own address. -/
def AddrOK (w : Nat × VB B C) : Prop := ∀ a g y, w.2 = .page a g y → a = w.1

theorem addrInv_vals {d img : Img (VB B C)} {es : List (List (Nat × VB B C))} (hA : AddrInv d)
    (hv : ∀ x, img x = d x ∨ ∃ e ∈ es, (x, img x) ∈ e) (hok : ∀ e ∈ es, ∀ w ∈ e, AddrOK w) :
    AddrInv img := by
  intro x a g y h
  rcases hv x with e | ⟨e, he, hm⟩
  · rw [e] at h; exact hA x a g y h
  · exact hok e he _ hm a g y h

theorem vEpochs_ok (d : Img (VB B C)) (s' : List B) : ∀ e ∈ vEpochs ck d s', ∀ w ∈ e, AddrOK w := by
  intro e he w hw a g y h
  simp only [vEpochs, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨i, z, _, rfl⟩ := mem_pw s' 0 w hw
    injection h with h1 _ _
    exact h1.symm
  · rw [(mem_rootW hw).2] at h; cases h

theorem vRepairW_ok (e : Img (VB B C)) : ∀ es ∈ vRepairW e, ∀ w ∈ es, AddrOK w := by
  intro es hes w hw a g y h
  obtain ⟨_, b, g', t, h', _, hw2⟩ := repair_writes e es hes w hw
  rw [hw2] at h; cases h

theorem hwv_le {d : Img (VB B C)} {x : Nat} (hx : x < 3) : hwv (d x) ≤ hwOf d := by
  unfold hwOf
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
  · exact Nat.le_max_left _ _
  · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

theorem hwOf_mono {d img : Img (VB B C)} (h : ∀ x, x < 3 → hwv (d x) ≤ hwv (img x)) :
    hwOf d ≤ hwOf img := by
  unfold hwOf
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  exact Nat.max_le.2 ⟨Nat.le_trans h0 (Nat.le_max_left _ _),
    Nat.max_le.2 ⟨Nat.le_trans h1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
      Nat.le_trans h2 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩⟩

/-- Generations bounded by one more than the high-water mark (the situation after any crash). -/
def GenInv1 (e : Img (VB B C)) : Prop := ∀ x a g y, e x = .page a g y → g ≤ hwOf e + 1

theorem genInv1_commitCrash {fm : FailureModel (VB B C)} (hf : HonestFlush fm) (hc : CrashSubset fm)
    {d img : Img (VB B C)} {s' : List B} {k : Nat} (hG : GenInv d)
    (h : CrashAfter fm d (epochProg (vEpochs ck d s')) k img) : GenInv1 img := by
  have hv := crash_vals hf hc h
  have hroot : ∀ x, x < 3 → img x = d x ∨ img x = newRoot ck d s' := by
    intro x hx
    rcases hv x with e | ⟨e, he, hm⟩
    · exact Or.inl e
    · right
      simp only [vEpochs, List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      · obtain ⟨i, z, _, hw⟩ := mem_pw s' 0 _ hm
        simp only [Prod.mk.injEq] at hw
        have := pa_ge (!actB d) i; omega
      · exact (mem_rootW hm).2
  have hmono : hwOf d ≤ hwOf img := hwOf_mono (fun x hx => by
    rcases hroot x hx with e | e
    · rw [e]; exact Nat.le_refl _
    · rw [e]; have := hwv_le (d := d) hx; show hwv (d x) ≤ hwOf d + 1; omega)
  intro x a g y himg
  rcases hv x with e | ⟨e, he, hm⟩
  · rw [e] at himg; have := hG x a g y himg; omega
  · simp only [vEpochs, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · obtain ⟨i, z, _, hw⟩ := mem_pw s' 0 _ hm
      simp only [Prod.mk.injEq] at hw
      rw [himg] at hw
      injection hw.2 with _ hg _
      omega
    · have h5 : img x = newRoot ck d s' := (mem_rootW hm).2
      rw [h5] at himg; cases himg

theorem genInv1_repairCrash {fm : FailureModel (VB B C)} (hf : HonestFlush fm) (hc : CrashSubset fm)
    {e img : Img (VB B C)} {k : Nat} (hG : GenInv1 e)
    (h : CrashAfter fm e ((vcow ck).repair e) k img) : GenInv1 img := by
  have hv := crash_vals hf hc h
  have hw : ∀ x, img x = e x ∨ ∃ b g t, rootK e = some (b, g, t) ∧ x < 3 ∧
      img x = .root b g (hwOf e + 1) t := by
    intro x
    rcases hv x with h1 | ⟨es, hes, hm⟩
    · exact Or.inl h1
    · right
      obtain ⟨hx, b, g, t, hh, hk, hw2⟩ := repair_writes e es hes _ hm
      refine ⟨b, g, t, hk, hx, ?_⟩
      unfold vRepairW repRoot at hes
      rw [hk] at hes
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hes
      subst hes
      exact (mem_rootW hm).2
  have hmono : hwOf e ≤ hwOf img := hwOf_mono (fun x hx => by
    rcases hw x with h1 | ⟨b, g, t, _, _, h1⟩
    · rw [h1]; exact Nat.le_refl _
    · rw [h1]; have := hwv_le (d := e) hx; show hwv (e x) ≤ hwOf e + 1; omega)
  intro x a g y himg
  rcases hw x with h1 | ⟨b, g', t, _, _, h1⟩
  · rw [h1] at himg; have := hG x a g y himg; omega
  · rw [h1] at himg; cases himg

theorem genInv1_interrupted {fm : FailureModel (VB B C)} (hf : HonestFlush fm) (hc : CrashSubset fm)
    {img e : Img (VB B C)} (hG : GenInv1 img) (h : Interrupted fm (vcow ck) img e) : GenInv1 e := by
  induction h with
  | refl => exact hG
  | step _ hcr ih => exact genInv1_repairCrash ck hf hc ih hcr

theorem addrInv_interrupted {fm : FailureModel (VB B C)} (hf : HonestFlush fm) (hc : CrashSubset fm)
    {img e : Img (VB B C)} (hA : AddrInv img) (h : Interrupted fm (vcow ck) img e) : AddrInv e := by
  induction h with
  | refl => exact hA
  | step _ hcr ih => exact addrInv_vals ih (crash_vals hf hc hcr) (vRepairW_ok _)

theorem repair_complete_shape {fm : FailureModel (VB B C)} (hf : HonestFlush fm)
    {e : Img (VB B C)} {dev : Dev (VB B C)} {r : List B}
    (hx : Exec fm ⟨e, []⟩ ((vcow ck).repair e) dev) (hr : vRecover ck dev.dur = some r) :
    ∃ b g t, rootK e = some (b, g, t) ∧ dev.dur = applyW e (rootW (.root b g (hwOf e + 1) t)) := by
  cases hk : rootK e with
  | none =>
    have hp : (vcow ck).repair e = epochProg [] := by
      show epochProg (vRepairW e) = _; unfold vRepairW repRoot; rw [hk]
    rw [hp] at hx
    have := exec_epochs hf [] e dev hx; subst this
    unfold vRecover at hr; rw [show durAfter e [] = e from rfl, hk] at hr; cases hr
  | some k =>
    obtain ⟨b, g, t⟩ := k
    have hp : (vcow ck).repair e = epochProg [rootW (.root b g (hwOf e + 1) t)] := by
      show epochProg (vRepairW e) = _; unfold vRepairW repRoot; rw [hk]
    rw [hp] at hx
    have := exec_epochs hf _ e dev hx; subst this
    exact ⟨b, g, t, rfl, rfl⟩

/-- Any transition system whose states are page lists (the abstract side of `vcow`). -/
abbrev TL (B Tx : Type) (Val : List B → Prop) (Adm : Tx → List B → Prop) (ap : Tx → List B → List B) :
    TSys := ⟨List B, Tx, Val, Adm, ap⟩

/-- **History invariant.** In every configuration a system running `vcow` can reach (any commits,
crashes at any point, interrupted and completed recoveries), every page carries its own address and
a generation at most the high-water mark. With `commit_fresh`, the previous content of an address
written by a commit never carries the generation that commit made active: K2 is detected
deterministically. -/
theorem sys_inv {Tx : Type} {Val : List B → Prop} {Adm : Tx → List B → Prop}
    {ap : Tx → List B → List B} {fm : FailureModel (VB B C)} (hf : HonestFlush fm)
    (hc : CrashSubset fm) {d₀ : Img (VB B C)} {s₀ : (TL B Tx Val Adm ap).State} (hG0 : GenInv d₀)
    (hA0 : AddrInv d₀) {d : Img (VB B C)} {s : (TL B Tx Val Adm ap).State}
    (h : SysReach (TL B Tx Val Adm ap) fm (vcow ck) d₀ s₀ d s) : GenInv d ∧ AddrInv d := by
  induction h with
  | init => exact ⟨hG0, hA0⟩
  | @commit d' s' t dev _ _ hx ih =>
    have := exec_epochs hf _ d' dev hx; subst this
    refine ⟨genInv_commit ck ih.1 _, addrInv_vals ih.2 (durAfter_vals _ d') (vEpochs_ok ck _ _)⟩
  | @crash d' s' t k img e dev r _ _ hcr hi hx hr ih =>
    have g1 := genInv1_interrupted ck hf hc (genInv1_commitCrash ck hf hc ih.1 hcr) hi
    obtain ⟨b, g, tg, hk, hdur⟩ := repair_complete_shape ck hf hx hr
    refine ⟨by rw [hdur]; exact genInv_repair g1, ?_⟩
    have a1 : AddrInv img := addrInv_vals ih.2 (crash_vals hf hc hcr) (vEpochs_ok ck _ _)
    have a2 : AddrInv e := addrInv_interrupted ck hf hc a1 hi
    rw [hdur]
    exact addrInv_vals a2 (durAfter_vals [rootW _] e) (fun es hes w hw a' g' y h' => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hes
      subst hes; rw [(mem_rootW hw).2] at h'; cases h')
  | @idleCrash d' s' k img e dev r _ hcr hi hx hr ih =>
    have himg : img = d' := crash_idle hc hcr
    subst himg
    have g1 := genInv1_interrupted ck hf hc (fun x a g y h => by have := ih.1 x a g y h; omega) hi
    obtain ⟨b, g, tg, hk, hdur⟩ := repair_complete_shape ck hf hx hr
    refine ⟨by rw [hdur]; exact genInv_repair g1, ?_⟩
    have a2 : AddrInv e := addrInv_interrupted ck hf hc ih.2 hi
    rw [hdur]
    exact addrInv_vals a2 (durAfter_vals [rootW _] e) (fun es hes w hw a' g' y h' => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hes
      subst hes; rw [(mem_rootW hw).2] at h'; cases h')

/-- **K2, deterministic, after a commit.** `d` is any clean image whose active root key is the one a
commit from `dPrev` installed (right after it, or after later recoveries, which keep the key and the
pages). If the last write to `a` is lost, so that `a` holds `dPrev a`, recovery returns `s` or fails. -/
theorem k2_after_commit {dPrev d : Img (VB B C)} {s s'' s' : List B} (hG : GenInv dPrev)
    (hk : rootK d = some (!actB dPrev, hwOf dPrev + 1, s'.map ck)) (hc : vClean d)
    (hr : vRecover ck d = some s) (a : Nat) (h : vRecover ck (upd d a (dPrev a)) = some s'') :
    s'' = s := by
  apply fault_k2 ck hc hr a (dPrev a) _ h
  intro y
  rw [gOf_of hk]
  exact (commit_fresh ck hG s').2 a a y

/-- **K3, deterministic, after a commit**: the write meant for `a` landed at `a'`; `a` keeps its
previous content `dPrev a`. Detected by the address field (at `a'`) and the generation (at `a`). -/
theorem k3_after_commit {dPrev d : Img (VB B C)} {s s'' s' : List B} (hG : GenInv dPrev)
    (hk : rootK d = some (!actB dPrev, hwOf dPrev + 1, s'.map ck)) (hc : vClean d)
    (hr : vRecover ck d = some s) (hA : AddrInv d) {a a' : Nat} (haa : a ≠ a')
    (h : vRecover ck (upd (upd d a (dPrev a)) a' (d a)) = some s'') : s'' = s := by
  rcases (fault_k3 ck hc hr hA haa (dPrev a) h).2 with e | ⟨y, hy⟩
  · exact e
  · rw [gOf_of hk] at hy; exact absurd hy ((commit_fresh ck hG s').2 a a y)

end Mech

/-! ## The spec's own admissible backend `cow` does not meet B2 -/

section CowLies

/-- `d₀` (ShadowRoot): active slot `false` holds `[0]`; the other slot holds a stale page `7`.
Committing `[1]` gives `c1`, which recovers `[1]`. -/
def c1 : Img (CBlk Nat) := upd (applyW d₀ (cowPages d₀ [1])) 0 (.root true 1)

theorem c1_recover : cowRecover c1 = some [1] := rfl

/-- K1 on the live page: `cow` returns a state that was never committed. -/
theorem cow_lies_k1 : cowRecover (upd c1 (slot true 0) (.page 5)) = some [5] := rfl

/-- K2 on the root (its last write lost): `cow` silently returns the older state `[0]`. -/
theorem cow_lies_k2 : cowRecover (upd c1 0 (d₀ 0)) = some [0] := rfl

/-- K3: the page write meant for `slot true 0` landed on `slot false 0`; `cow` returns the stale `[7]`. -/
theorem cow_lies_k3 :
    cowRecover (upd (upd c1 (slot true 0) (d₀ (slot true 0))) (slot false 0) (c1 (slot true 0))) =
      some [7] := rfl

/-- All three are wrong answers, although `cow` is admissible (`cow_correct`). -/
theorem cow_admissible_but_lies :
    Correct (fmReorder (CBlk Nat)) (cow (B := Nat)) ∧
      cowRecover (upd c1 (slot true 0) (.page 5)) ≠ some [1] ∧
      cowRecover (upd c1 0 (d₀ 0)) ≠ some [1] ∧
      cowRecover (upd (upd c1 (slot true 0) (d₀ (slot true 0))) (slot false 0) (c1 (slot true 0))) ≠
        some [1] :=
  ⟨cow_correct (fmReorder_honest _) (fmReorder_subset _), by rw [cow_lies_k1]; decide,
    by rw [cow_lies_k2]; decide, by rw [cow_lies_k3]; decide⟩

end CowLies

#print axioms vcow_correct
#print axioms fault_root
#print axioms fault_one
#print axioms fault_k3
#print axioms fault_cr
#print axioms read_one
#print axioms commit_fresh
#print axioms sys_inv
#print axioms k2_after_commit
#print axioms k3_after_commit
#print axioms cow_admissible_but_lies

end Quintessence.Validation.PB2
