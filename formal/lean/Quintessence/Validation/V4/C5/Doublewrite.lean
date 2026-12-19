/-!
# V4-C5: InnoDB doublewrite buffer and torn-page recovery — S-level model

Status: **Machine-checked** (no `sorry`, no `admit`, no added axioms, no `native_decide`).
Challenge-specific; it does **not** import the C-5/C-6 machine. It is the S-level (FS-13)
semantics of the construction in `validation/results/round4/V4-C5.md`, for one page and its
doublewrite slot (the general per-page theorems), plus a tag-based slot lookup and the batch's
device-action list.

* Page images carry an LSN and data; a page has `S` sectors; sector `j` of image `i` is `(i, j)`.
  A torn write mixes old and new sectors (`mix`). The checksum is modelled exactly: `check`
  accepts a sector list iff it is the full image of one version (the challenge's assumption that
  checksums detect tears, with no collisions).
* Redo: physical records `(lsn, dat)`, applied iff `page.lsn < record.lsn` (`apply1`, `redo`).
* `recoverPage`: home image if intact; else, in DETECT_AND_RECOVER, the intact doublewrite image;
  else `torn` (DETECT_ONLY) or `corrupt` (OFF).
* Obligation 1 (DETECT_AND_RECOVER, every crash point, including during recovery):
  `dr_crash1`, `dr_crash3`, `dr_after4`, `dr_crash_recovery`.
* Obligation 2 (DETECT_ONLY: torn page reported; no torn page silently accepted):
  `detect_torn`, `detect_ok_only_intact`.
* Obligation 3 (OFF: torn page gives `corrupt`): `off_torn`.
* Obligation 4 (torn doublewrite slot ignored, home intact): `dr_crash1` (any landed set).
* Obligation 5 (`NotDynamic`): `setMode`, `ex_notdynamic`.
* Cost: `batch_fsyncs` (2 fsyncs per batch, any size), `batch_writes` (each page written twice).
* Identity: `dwFind` restores by tag, not by slot position (`ex_tag_not_position`).
* The example run (S = 2): `ex_*`.
-/

namespace Quintessence.Validation.V4.C5

structure Img where
  lsn : Nat
  dat : Nat
  deriving DecidableEq, Repr

/-- A sector value: the image it belongs to and its position in the page. -/
abbrev Sec := Img × Nat

def image (i : Img) (S : Nat) : List Sec := (List.range S).map (fun j => (i, j))

/-- A write of `n` over `o` in which sector `j` landed iff `L[j] = true`. -/
def mix (o n : List Sec) (L : List Bool) : List Sec :=
  List.zipWith (fun (p : Sec × Sec) (b : Bool) => if b then p.2 else p.1) (List.zip o n) L

/-- The checksum test: accept exactly the full image of one version. -/
def check (S : Nat) (ss : List Sec) : Option Img :=
  match ss with
  | [] => none
  | (i, _) :: _ => if ss = image i S then some i else none

/-! ## Redo -/

def apply1 (cur : Img) (r : Nat × Nat) : Img := if cur.lsn < r.1 then ⟨r.1, r.2⟩ else cur

def redo (b : Img) (rs : List (Nat × Nat)) : Img := rs.foldl apply1 b

theorem redo_noop (b : Img) (rs : List (Nat × Nat)) (h : ∀ r ∈ rs, r.1 ≤ b.lsn) :
    redo b rs = b := by
  induction rs generalizing b with
  | nil => rfl
  | cons r rs ih =>
    have hr : ¬ b.lsn < r.1 := Nat.not_lt.mpr (h r (List.mem_cons_self ..))
    simp only [redo, List.foldl_cons, apply1, hr, ite_false]
    exact ih b (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Recovering from the flushed image `n` or from the old image `o` gives the same page, provided
`n` is `o` with the records `rs₁` applied and every record of `rs₁` is at most `n`'s LSN. -/
theorem redo_from_flushed (o n : Img) (rs₁ rs₂ : List (Nat × Nat))
    (hn : n = redo o rs₁) (hle : ∀ r ∈ rs₁, r.1 ≤ n.lsn) :
    redo n (rs₁ ++ rs₂) = redo o (rs₁ ++ rs₂) := by
  simp only [redo, List.foldl_append]
  have h1 : rs₁.foldl apply1 n = n := redo_noop n rs₁ hle
  rw [h1]
  have h2 : rs₁.foldl apply1 o = n := hn.symm
  rw [h2]

/-! ## The checksum and torn writes -/

theorem check_image (i : Img) (S : Nat) (hS : 0 < S) : check S (image i S) = some i := by
  cases S with
  | zero => exact absurd hS (Nat.lt_irrefl 0)
  | succ k =>
    have : image i (k+1) = (i, 0) :: (List.range k).map (fun j => (i, j+1)) := by
      simp [image, List.range_succ_eq_map]
    rw [this]
    simp [check, ← this]

/-- Every sector of `ss` belongs to image `o` or image `n`. -/
def FromON (o n : Img) (ss : List Sec) : Prop := ∀ x ∈ ss, x.1 = o ∨ x.1 = n

theorem fromON_image_l (o n : Img) (S : Nat) : FromON o n (image o S) := by
  intro x hx
  simp only [image, List.mem_map] at hx
  obtain ⟨j, _, rfl⟩ := hx
  exact Or.inl rfl

theorem fromON_image_r (o n : Img) (S : Nat) : FromON o n (image n S) := by
  intro x hx
  simp only [image, List.mem_map] at hx
  obtain ⟨j, _, rfl⟩ := hx
  exact Or.inr rfl

theorem mem_mix (a b : List Sec) (L : List Bool) (x : Sec) (hx : x ∈ mix a b L) :
    x ∈ a ∨ x ∈ b := by
  induction a generalizing b L with
  | nil => simp [mix] at hx
  | cons a0 as ih =>
    cases b with
    | nil => simp [mix] at hx
    | cons b0 bs =>
      cases L with
      | nil => simp [mix] at hx
      | cons l0 ls =>
        simp only [mix, List.zip_cons_cons, List.zipWith_cons_cons, List.mem_cons] at hx
        rcases hx with hx | hx
        · cases l0 with
          | true => simp at hx; subst hx; simp
          | false => simp at hx; subst hx; simp
        · rcases ih bs ls hx with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr (List.mem_cons_of_mem _ h)

theorem fromON_mix (o n : Img) (a b : List Sec) (L : List Bool)
    (ha : FromON o n a) (hb : FromON o n b) : FromON o n (mix a b L) := by
  intro x hx
  rcases mem_mix a b L x hx with h | h
  · exact ha x h
  · exact hb x h

/-- If a page whose sectors all come from `o` or `n` passes the checksum, it is `o` or `n`. -/
theorem check_fromON (o n h : Img) (S : Nat) (ss : List Sec)
    (hss : FromON o n ss) (hc : check S ss = some h) : h = o ∨ h = n := by
  cases ss with
  | nil => simp [check] at hc
  | cons x xs =>
    obtain ⟨i, j⟩ := x
    have hx : i = o ∨ i = n := hss (i, j) (List.mem_cons_self ..)
    simp only [check] at hc
    split at hc
    · simp only [Option.some.injEq] at hc
      subst hc
      exact hx
    · simp at hc

/-! ## Recovery of one page -/

inductive Mode where
  | dr | detect | off
  deriving DecidableEq, Repr

inductive Res where
  | ok (img : Img)
  | torn
  | corrupt
  deriving DecidableEq, Repr

def recoverPage (S : Nat) (m : Mode) (home dw : List Sec) (rs : List (Nat × Nat)) : Res :=
  match check S home with
  | some h => .ok (redo h rs)
  | none =>
    match m with
    | .dr =>
      match check S dw with
      | some d => .ok (redo d rs)
      | none => .corrupt
    | .detect => .torn
    | .off => .corrupt

/-- The hypotheses shared by the D&R theorems: `n` is the flushed image, built from the old home
image `o` by the durable records `rs₁`; `rs₂` are the durable records after it (WAL rule). -/
structure Flush (o n : Img) (rs₁ : List (Nat × Nat)) : Prop where
  hn : n = redo o rs₁
  hle : ∀ r ∈ rs₁, r.1 ≤ n.lsn

/-- Crash in step 1 or 2: the doublewrite slot may be torn in any way; the home page is intact
(home writes start only after the doublewrite fsync). Recovery is `Ok` with all durable redo. -/
theorem dr_crash1 (S : Nat) (hS : 0 < S) (o n : Img) (dwPrev : List Sec) (L : List Bool)
    (rs : List (Nat × Nat)) :
    recoverPage S .dr (image o S) (mix dwPrev (image n S) L) rs = .ok (redo o rs) := by
  simp [recoverPage, check_image o S hS]

/-- Crash in step 3 or 4 with any sectors of the home page landed: `Ok`, with all durable redo. -/
theorem dr_crash3 (S : Nat) (hS : 0 < S) (o n : Img) (rs₁ rs₂ : List (Nat × Nat))
    (hf : Flush o n rs₁) (L : List Bool) :
    recoverPage S .dr (mix (image o S) (image n S) L) (image n S) (rs₁ ++ rs₂)
      = .ok (redo o (rs₁ ++ rs₂)) := by
  have hon : FromON o n (mix (image o S) (image n S) L) :=
    fromON_mix o n _ _ L (fromON_image_l o n S) (fromON_image_r o n S)
  unfold recoverPage
  cases hc : check S (mix (image o S) (image n S) L) with
  | some h =>
    rcases check_fromON o n h S _ hon hc with h1 | h1
    · rw [h1]
    · rw [h1]; exact congrArg Res.ok (redo_from_flushed o n rs₁ rs₂ hf.hn hf.hle)
  | none =>
    simp only [check_image n S hS, redo_from_flushed o n rs₁ rs₂ hf.hn hf.hle]

/-- After step 4: `Ok`. -/
theorem dr_after4 (S : Nat) (hS : 0 < S) (o n : Img) (rs₁ rs₂ : List (Nat × Nat))
    (hf : Flush o n rs₁) :
    recoverPage S .dr (image n S) (image n S) (rs₁ ++ rs₂) = .ok (redo o (rs₁ ++ rs₂)) := by
  simp [recoverPage, check_image n S hS, redo_from_flushed o n rs₁ rs₂ hf.hn hf.hle]

/-- A crash **during recovery**: the restore of the doublewrite image over the torn home page is
itself torn in any way (`L′`). Recovering again still gives `Ok` with the same page: recovery is
idempotent across interrupted recoveries (I3). -/
theorem dr_crash_recovery (S : Nat) (hS : 0 < S) (o n : Img) (rs₁ rs₂ : List (Nat × Nat))
    (hf : Flush o n rs₁) (L L' : List Bool) :
    recoverPage S .dr (mix (mix (image o S) (image n S) L) (image n S) L') (image n S)
      (rs₁ ++ rs₂) = .ok (redo o (rs₁ ++ rs₂)) := by
  have hon : FromON o n (mix (mix (image o S) (image n S) L) (image n S) L') :=
    fromON_mix o n _ _ L'
      (fromON_mix o n _ _ L (fromON_image_l o n S) (fromON_image_r o n S))
      (fromON_image_r o n S)
  unfold recoverPage
  cases hc : check S (mix (mix (image o S) (image n S) L) (image n S) L') with
  | some h =>
    rcases check_fromON o n h S _ hon hc with h1 | h1
    · rw [h1]
    · rw [h1]; exact congrArg Res.ok (redo_from_flushed o n rs₁ rs₂ hf.hn hf.hle)
  | none =>
    simp only [check_image n S hS, redo_from_flushed o n rs₁ rs₂ hf.hn hf.hle]

/-- DETECT_ONLY: a page that fails the checksum is reported torn. -/
theorem detect_torn (S : Nat) (home dw : List Sec) (rs : List (Nat × Nat))
    (h : check S home = none) : recoverPage S .detect home dw rs = .torn := by
  simp [recoverPage, h]

/-- DETECT_ONLY: `Ok` only for a page that passed the checksum; no torn page is ever silently
accepted. -/
theorem detect_ok_only_intact (S : Nat) (home dw : List Sec) (rs : List (Nat × Nat)) (i : Img)
    (h : recoverPage S .detect home dw rs = .ok i) : ∃ g, check S home = some g ∧ i = redo g rs := by
  unfold recoverPage at h
  cases hc : check S home with
  | none => simp [hc] at h
  | some g => simp [hc] at h; exact ⟨g, rfl, h.symm⟩

/-- OFF: a page that fails the checksum gives `corrupt`. -/
theorem off_torn (S : Nat) (home dw : List Sec) (rs : List (Nat × Nat))
    (h : check S home = none) : recoverPage S .off home dw rs = .corrupt := by
  simp [recoverPage, h]

/-! ## Mode changes, the WAL rule, slots by tag, the batch's actions -/

/-- `setMode`: transitions to or from OFF are refused (`none` = `NotDynamic`). -/
def setMode (cur new : Mode) : Option Mode :=
  if cur = new then some new
  else if cur = .off ∨ new = .off then none else some new

/-- `flushBatch`'s WAL guard: `false` = `WALViolation`. -/
def walOK (pageLsns : List Nat) (redoDurable : Nat) : Bool := pageLsns.all (· ≤ redoDurable)

/-- The doublewrite area: slots tagged with a page number. Restoration finds the slot by its tag
and requires an intact image. -/
def dwFind (S : Nat) (dw : List (Nat × List Sec)) (p : Nat) : Option Img :=
  match dw.find? (fun e => e.1 == p && (check S e.2).isSome) with
  | some e => check S e.2
  | none => none

inductive Act where
  | dwWrite (p : Nat) | fsyncDW | homeWrite (p : Nat) | fsyncData
  deriving DecidableEq, Repr

def batchActs (ps : List Nat) : List Act :=
  ps.map Act.dwWrite ++ [Act.fsyncDW] ++ ps.map Act.homeWrite ++ [Act.fsyncData]

def Act.isFsync : Act → Bool
  | .fsyncDW => true | .fsyncData => true | _ => false

def Act.isWrite : Act → Bool
  | .dwWrite _ => true | .homeWrite _ => true | _ => false

theorem batch_fsyncs (ps : List Nat) : ((batchActs ps).filter Act.isFsync).length = 2 := by
  have h1 : (ps.map Act.dwWrite).filter Act.isFsync = [] := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [Act.isFsync, ih]
  have h2 : (ps.map Act.homeWrite).filter Act.isFsync = [] := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [Act.isFsync, ih]
  simp only [batchActs, List.filter_append, h1, h2, List.length_append]
  rfl

theorem filter_dw_write (ps : List Nat) :
    ((ps.map Act.dwWrite).filter Act.isWrite).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.map_cons, List.filter_cons_of_pos rfl, List.length_cons, ih, List.length_cons]

theorem filter_home_write (ps : List Nat) :
    ((ps.map Act.homeWrite).filter Act.isWrite).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.map_cons, List.filter_cons_of_pos rfl, List.length_cons, ih, List.length_cons]

theorem batch_writes (ps : List Nat) :
    ((batchActs ps).filter Act.isWrite).length = 2 * ps.length := by
  simp only [batchActs, List.filter_append, List.length_append, filter_dw_write,
    filter_home_write]
  simp [Act.isWrite]
  omega

/-! ## The example run (S = 2): page 7, v1 = LSN 10, v2 = LSN 20, redo record 20 durable -/

def v1 : Img := ⟨10, 1⟩
def v2 : Img := ⟨20, 2⟩
def rs : List (Nat × Nat) := [(20, 2)]
def garbage : List Sec := image ⟨0, 0⟩ 2

/-- Crash in step 1, slot torn: slot ignored, home v1 intact, redo 20 applies: `Ok`, v2. -/
theorem ex_crash1 : recoverPage 2 .dr (image v1 2) (mix garbage (image v2 2) [true, false]) rs
    = .ok v2 := by decide

/-- The torn slot really fails the checksum. -/
theorem ex_slot_torn : check 2 (mix garbage (image v2 2) [true, false]) = none := by decide

/-- Crash in step 3, home torn (sector 0 new, sector 1 old). -/
def tornHome : List Sec := mix (image v1 2) (image v2 2) [true, false]

theorem ex_home_torn : check 2 tornHome = none := by decide

/-- DETECT_AND_RECOVER: restored from the doublewrite image v2 (LSN 20), redo 20 skipped: v2. -/
theorem ex_crash3_dr : recoverPage 2 .dr tornHome (image v2 2) rs = .ok v2 := by decide

theorem ex_crash3_detect : recoverPage 2 .detect tornHome (image v2 2) rs = .torn := by decide

theorem ex_crash3_off : recoverPage 2 .off tornHome (image v2 2) rs = .corrupt := by decide

theorem ex_after4 : recoverPage 2 .dr (image v2 2) (image v2 2) rs = .ok v2 := by decide

theorem ex_notdynamic : setMode .detect .off = none ∧ setMode .dr .detect = some .detect ∧
    setMode .off .dr = none := by decide

theorem ex_walviolation : walOK [30] 20 = false := by decide

/-- Restoration by tag: the slot for page 7 is found at position 2 behind a slot for page 3. -/
theorem ex_tag_not_position :
    dwFind 2 [(3, image ⟨5, 5⟩ 2), (7, image v2 2)] 7 = some v2 := by decide

end Quintessence.Validation.V4.C5
