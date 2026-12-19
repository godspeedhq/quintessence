import Quintessence.C6.PFs6

/-!
# M6-6 (C6-P(i)), piece 3: the file namespace (FA-NS (a)–(e))

Status: **Machine-checked.** Spec: `foundations/candidates/C-6.5.md` Δ-P2 (FA-NS(a), Fix 104), C-6.4
Δ-P2 ((a) with FA-1′ for `dsync`; (e), Fix 97), and C-6.3 Δ-P2 ((a) Fix 83, (b) Fix 77, (c), (d), and
(e) Fix 84).

A namespace maps paths to files. Actions are `create`, `unlink` and `rename`, and each one changes
the directories of its paths. Every pending action carries the directories that have not yet been
synced. A `dsync(d)` clears `d` from every pending action. Then an action becomes **durable** iff it
has no unsynced directory and no earlier pending action depends on it (FA-NS(a), Fix 83: "it and
every earlier action it depends on"). Two actions are **dependent** iff they name a common path
(FA-NS(b)). Without hard links, "one names a file the other creates" is a case of this.

* **`ns_closed6`**: FA-NS(a) to (b), the [IA] of C-6.3. The durable set is closed under earlier
  dependent actions: no pending action is an earlier dependency of a durable one. A `crash(power)`
  keeps a dependency-closed subset of the pending actions, applied in issue order, with `rename`
  atomic (`NStep.crashPower`). A `crash(proc)` changes nothing (FA-NS(d)).
* **`ns_sticky6`**: FA-NS(e), Fix 84/97. After an I/O failure on a file system, every later `dsync`
  and namespace action on it reports `err` until a remount.
* **`ns_remount6`**: FA-NS(e). After a remount that does not alter names, the visible namespace of
  that file system equals its durable namespace.
* **`dsync_err_if6`**, **`dsync_err_only_if6`**: FA-NS(a) with Fix 104. A `dsync(d)` reports `err`
  if an I/O failure affected a namespace action in `d`. It reports `err` only if an I/O failure
  occurred on `d`'s file system since that file system's last remount.

File content and names are independent (FA-NS(c)). This model has no content.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C6.P

/-- Namespace actions. -/
inductive NAct where
  | create (p f : Nat)
  | unlink (p : Nat)
  | rename (p q : Nat)
  deriving DecidableEq

/-- The paths an action names. -/
def NAct.paths : NAct → List Nat
  | .create p _ => [p]
  | .unlink p => [p]
  | .rename p q => [p, q]

/-- **Dependency** (FA-NS(b)): a common path. -/
def NDep (a b : NAct) : Prop := ∃ p ∈ a.paths, p ∈ b.paths

instance (a b : NAct) : Decidable (NDep a b) := by unfold NDep; exact inferInstance

/-- The effect of an action on a namespace (`rename` is atomic: `q` denotes its old file or `p`'s). -/
def NAct.app : NAct → (Nat → Option Nat) → (Nat → Option Nat)
  | .create p f, n => setF n p (some f)
  | .unlink p, n => setF n p none
  | .rename p q, n => match n p with
    | some f => setF (setF n p none) q (some f)
    | none => n

/-- Apply actions in issue order. -/
def appL : (Nat → Option Nat) → List NAct → (Nat → Option Nat)
  | n, [] => n
  | n, a :: as => appL (a.app n) as

/-- A pending action: issue index, action, directories not yet synced. -/
structure Pend where
  i : Nat
  a : NAct
  uns : List Nat

/-- Promotion after a `dsync`: an action becomes durable iff it has no unsynced directory and no
earlier still-pending action depends on it. Returns the durable namespace, the still-pending
actions, and the newly durable ones. -/
def promote : (Nat → Option Nat) → List Pend → List Pend → (Nat → Option Nat) × List Pend × List Pend
  | n, kept, [] => (n, kept, [])
  | n, kept, x :: xs =>
    if x.uns = [] ∧ ∀ y ∈ kept, ¬ NDep y.a x.a then
      let r := promote (x.a.app n) kept xs
      (r.1, r.2.1, x :: r.2.2)
    else promote n (kept ++ [x]) xs

section Model
variable (dirOf : Nat → Nat) (fsOf : Nat → Nat)

/-- The file systems an action touches. -/
def NAct.fss (a : NAct) : List Nat := a.paths.map (fun p => fsOf (dirOf p))

/-- Namespace state. `dlog` is a ghost record of the durable actions (issue index, action). -/
structure NsSt where
  dns : Nat → Option Nat
  pa : List Pend
  nxt : Nat
  err : Nat → Bool
  dlog : List (Nat × NAct)

/-- The visible namespace: the durable one updated by every pending action. -/
def visNs (s : NsSt) : Nat → Option Nat := appL s.dns (s.pa.map Pend.a)

/-- Namespace events. `actFail` and `dsyncFail` are I/O failures (FA-NS(e)). -/
inductive NEv where
  | act (a : NAct)
  | actFail (a : NAct)
  | dsync (d : Nat)
  | dsyncFail (d : Nat)
  | crashProc
  | crashPower (A : List Nat)
  | remount (φ : Nat)

/-- A dependency-closed subset of the pending actions, by issue index (FA-NS(b), Fix 77). -/
def DepClosed (pa : List Pend) (A : List Nat) : Prop :=
  ∀ x ∈ pa, ∀ y ∈ pa, y.i < x.i → NDep y.a x.a → x.i ∈ A → y.i ∈ A

/-- When an event may occur. -/
def NEnabled (s : NsSt) : NEv → Prop
  | .crashPower A => DepClosed s.pa A
  | _ => True

/-- The effect of an event and its outcome (`some true` = `ok`, `some false` = `err`). -/
def nstep (s : NsSt) : NEv → NsSt × Option Bool
  | .act a =>
    if ∃ φ ∈ a.fss dirOf fsOf, s.err φ = true then (s, some false)
    else ({ s with pa := s.pa ++ [⟨s.nxt, a, a.paths.map dirOf⟩], nxt := s.nxt + 1 }, some true)
  | .actFail a => ({ s with err := fun φ => if φ ∈ a.fss dirOf fsOf then true else s.err φ }, some false)
  | .dsync d =>
    if s.err (fsOf d) = true then (s, some false)
    else
      let r := promote s.dns [] (s.pa.map (fun x => { x with uns := x.uns.filter (· != d) }))
      ({ s with dns := r.1, pa := r.2.1, dlog := s.dlog ++ r.2.2.map (fun x => (x.i, x.a)) }, some true)
  | .dsyncFail d => ({ s with err := setF s.err (fsOf d) true }, some false)
  | .crashProc => (s, none)
  | .crashPower A =>
    ({ s with dns := appL s.dns ((s.pa.filter (fun x => x.i ∈ A)).map Pend.a), pa := [] }, none)
  | .remount φ =>
    ({ s with err := setF s.err φ false, pa := s.pa.filter (fun x => φ ∉ x.a.fss dirOf fsOf) }, none)

/-- Namespace runs. -/
inductive NRun : NsSt → List NEv → NsSt → Prop
  | nil (s : NsSt) : NRun s [] s
  | cons {s s' : NsSt} {e : NEv} {es : List NEv} :
      NEnabled s e → NRun (nstep dirOf fsOf s e).1 es s' → NRun s (e :: es) s'

end Model

/-! ## Promotion -/

theorem promote_spec (n : Nat → Option Nat) (kept xs : List Pend)
    (hs : ((kept ++ xs).map Pend.i).Pairwise (· < ·)) :
    (∀ y ∈ (promote n kept xs).2.1, y ∈ kept ∨ y ∈ xs) ∧
    (∀ x ∈ (promote n kept xs).2.2, x ∈ xs ∧ ∀ y ∈ (promote n kept xs).2.1, y.i < x.i → ¬ NDep y.a x.a) ∧
    ((promote n kept xs).2.1.map Pend.i).Pairwise (· < ·) := by
  induction xs generalizing n kept with
  | nil => simp only [promote]; exact ⟨fun y hy => Or.inl hy, fun x hx => (by cases hx), by simpa using hs⟩
  | cons x xs ih =>
    simp only [promote]
    split
    · next hc =>
      have hs' : ((kept ++ xs).map Pend.i).Pairwise (· < ·) := by
        simp only [List.map_append, List.map_cons] at hs ⊢
        exact (List.pairwise_append.1 hs).elim fun h1 h2 => List.pairwise_append.2
          ⟨h1, (List.pairwise_cons.1 h2.1).2, fun a ha b hb => h2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
      obtain ⟨i1, i2, i3⟩ := ih (x.a.app n) kept hs'
      refine ⟨fun y hy => (i1 y hy).imp id (List.mem_cons_of_mem _), fun z hz => ?_, i3⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · refine ⟨List.mem_cons_self, fun y hy hyz => ?_⟩
        rcases i1 y hy with hk | hk
        · exact hc.2 y hk
        · exfalso
          simp only [List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons] at hs
          have := hs.2.1.1 y.i (List.mem_map_of_mem hk)
          omega
      · obtain ⟨a1, a2⟩ := i2 z hz
        exact ⟨List.mem_cons_of_mem _ a1, a2⟩
    · have hs' : (((kept ++ [x]) ++ xs).map Pend.i).Pairwise (· < ·) := by simpa using hs
      obtain ⟨i1, i2, i3⟩ := ih n (kept ++ [x]) hs'
      refine ⟨fun y hy => ?_, fun z hz => ?_, i3⟩
      · rcases i1 y hy with hk | hk
        · rcases List.mem_append.1 hk with hk | hk
          · exact Or.inl hk
          · simp at hk; exact Or.inr (hk ▸ List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem _ hk)
      · obtain ⟨a1, a2⟩ := i2 z hz
        exact ⟨List.mem_cons_of_mem _ a1, a2⟩

theorem promote_dlog_idx (n : Nat → Option Nat) (kept xs : List Pend) :
    ∀ x ∈ (promote n kept xs).2.2, x ∈ xs := by
  induction xs generalizing n kept with
  | nil => intro x hx; cases hx
  | cons x xs ih =>
    intro z hz
    simp only [promote] at hz
    split at hz
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ z hz)
    · exact List.mem_cons_of_mem _ (ih _ _ z hz)

/-! ## FA-NS(a)–(b): the durable set is dependency-closed -/

section Inv
variable {dirOf fsOf : Nat → Nat}

/-- **Closure invariant.** Pending indices increase and lie below `nxt`; every durable action was
issued before `nxt`; and no pending action is an earlier dependency of a durable one. -/
structure NClosed (s : NsSt) : Prop where
  sorted : (s.pa.map Pend.i).Pairwise (· < ·)
  below : ∀ x ∈ s.pa, x.i < s.nxt
  dbelow : ∀ x ∈ s.dlog, x.1 < s.nxt
  closed : ∀ y ∈ s.pa, ∀ x ∈ s.dlog, y.i < x.1 → ¬ NDep y.a x.2

theorem nclosed_init (n : Nat → Option Nat) (err : Nat → Bool) : NClosed ⟨n, [], 0, err, []⟩ :=
  ⟨List.Pairwise.nil, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem nclosed_step (s : NsSt) (e : NEv) (hI : NClosed s) : NClosed (nstep dirOf fsOf s e).1 := by
  obtain ⟨h1, h2, h4, h3⟩ := hI
  cases e with
  | act a =>
    simp only [nstep]
    split
    · exact ⟨h1, h2, h4, h3⟩
    · refine ⟨?_, fun x hx => ?_, fun x hx => Nat.lt_succ_of_lt (h4 x hx), fun y hy x hx => ?_⟩
      · simp only [List.map_append, List.map_cons, List.map_nil]
        exact List.pairwise_append.2 ⟨h1, List.pairwise_singleton _ _, fun a ha b hb => by
          simp at hb; subst hb; obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha; exact h2 z hz⟩
      · rcases List.mem_append.1 hx with hx | hx
        · exact Nat.lt_succ_of_lt (h2 x hx)
        · simp at hx; subst hx; exact Nat.lt_succ_self _
      · rcases List.mem_append.1 hy with hy | hy
        · exact h3 y hy x hx
        · simp at hy; subst hy
          intro hlt; have := h4 x hx; simp only at hlt; omega
  | actFail a => exact ⟨h1, h2, h4, h3⟩
  | dsync d =>
    simp only [nstep]
    split
    · exact ⟨h1, h2, h4, h3⟩
    · have hm : ∀ y ∈ s.pa.map (fun (x : Pend) => { x with uns := x.uns.filter (· != d) }),
          ∃ y0 ∈ s.pa, y.i = y0.i ∧ y.a = y0.a := by
        intro y hy; obtain ⟨y0, hy0, rfl⟩ := List.mem_map.1 hy; exact ⟨y0, hy0, rfl, rfl⟩
      have hs : (([] ++ s.pa.map (fun (x : Pend) => { x with uns := x.uns.filter (· != d) })).map Pend.i).Pairwise (· < ·) := by
        simpa [List.map_map, Function.comp_def] using h1
      obtain ⟨p1, p2, p3⟩ := promote_spec s.dns [] _ hs
      refine ⟨p3, fun x hx => ?_, fun x hx => ?_, fun y hy x hx => ?_⟩
      · rcases p1 x hx with hx | hx
        · cases hx
        · obtain ⟨y0, hy0, he, _⟩ := hm x hx; rw [he]; exact h2 y0 hy0
      · rcases List.mem_append.1 hx with hx | hx
        · exact h4 x hx
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
          obtain ⟨y0, hy0, he, _⟩ := hm z (p2 z hz).1
          show z.i < s.nxt; rw [he]; exact h2 y0 hy0
      · obtain ⟨y0, hy0, hyi, hya⟩ := (p1 y hy).elim (fun h => by cases h) (hm y)
        rcases List.mem_append.1 hx with hx | hx
        · rw [hyi, hya]; exact h3 y0 hy0 x hx
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
          exact (p2 z hz).2 y hy
  | dsyncFail d => exact ⟨h1, h2, h4, h3⟩
  | crashProc => exact ⟨h1, h2, h4, h3⟩
  | crashPower A =>
    exact ⟨List.Pairwise.nil, (fun _ h => by cases h), h4, (fun _ h => by cases h)⟩
  | remount φ =>
    have hsub : (s.pa.filter (fun x => φ ∉ x.a.fss dirOf fsOf)).Sublist s.pa := List.filter_sublist
    exact ⟨List.Pairwise.sublist (hsub.map _) h1, fun x hx => h2 x (hsub.subset hx), h4,
      fun y hy => h3 y (hsub.subset hy)⟩

/-- **FA-NS(a)–(b): the durable set is dependency-closed** (C-6.3 Δ-P2 [IA]). Along every run from
an empty namespace history, no pending action is an earlier dependency of a durable action. So the
durable set is closed under earlier dependent actions, and a power crash (which keeps a
dependency-closed subset of the pending actions, `DepClosed`) leaves a well-defined outcome. -/
theorem ns_closed6 {s s1 : NsSt} {es : List NEv} (hr : NRun dirOf fsOf s es s1) (hI : NClosed s) :
    NClosed s1 := by
  induction hr with
  | nil => exact hI
  | cons _ _ ih => exact ih (nclosed_step _ _ hI)

/-! ## FA-NS(e): sticky errors and remounts -/

/-- An I/O failure on file system `φ`. -/
def FailOn (dirOf fsOf : Nat → Nat) (φ : Nat) : NEv → Prop
  | .actFail a => φ ∈ a.fss dirOf fsOf
  | .dsyncFail d => fsOf d = φ
  | _ => False

theorem err_step (s : NsSt) (e : NEv) (φ : Nat) (he : e ≠ .remount φ) (h : s.err φ = true) :
    (nstep dirOf fsOf s e).1.err φ = true := by
  cases e with
  | act a => simp only [nstep]; split <;> exact h
  | actFail a => simp only [nstep]; split <;> simp_all
  | dsync d => simp only [nstep]; split <;> exact h
  | dsyncFail d =>
    show setF s.err (fsOf d) true φ = true
    by_cases hφ : φ = fsOf d
    · subst hφ; simp
    · rw [setF_other _ _ hφ]; exact h
  | crashProc => exact h
  | crashPower A => exact h
  | remount ψ =>
    have hne : φ ≠ ψ := fun e => he (e ▸ rfl)
    show setF s.err ψ false φ = true
    rw [setF_other _ _ hne]; exact h

/-- **FA-NS(e) sticky errors** (Fix 84, Fix 97). After an I/O failure on file system `φ`, and until a
remount of `φ`, every `dsync` of a directory on `φ` and every namespace action on `φ` reports `err`. -/
theorem ns_sticky6 {s s1 : NsSt} {es : List NEv} (hr : NRun dirOf fsOf s es s1) {φ : Nat}
    (h : s.err φ = true) (hnr : ∀ e ∈ es, e ≠ .remount φ) :
    s1.err φ = true ∧ (∀ d, fsOf d = φ → (nstep dirOf fsOf s1 (.dsync d)).2 = some false) ∧
      ∀ a, φ ∈ a.fss dirOf fsOf → (nstep dirOf fsOf s1 (.act a)).2 = some false := by
  have he : s1.err φ = true := by
    induction hr with
    | nil => exact h
    | cons _ _ ih =>
      exact ih (err_step _ _ φ (hnr _ List.mem_cons_self) h) (fun e he => hnr e (List.mem_cons_of_mem _ he))
  refine ⟨he, fun d hd => ?_, fun a ha => ?_⟩
  · simp only [nstep]; rw [if_pos (by rw [hd]; exact he)]
  · simp only [nstep]; rw [if_pos ⟨φ, ha, he⟩]

theorem app_other (a : NAct) (n : Nat → Option Nat) (p : Nat) (hp : p ∉ a.paths) : a.app n p = n p := by
  cases a with
  | create q f => simp only [NAct.paths, List.mem_singleton] at hp; simp [NAct.app, setF, hp]
  | unlink q => simp only [NAct.paths, List.mem_singleton] at hp; simp [NAct.app, setF, hp]
  | rename q r =>
    simp only [NAct.paths, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil] at hp
    simp only [NAct.app]
    cases hq : n q <;> simp [setF, hp.1, hp.2.1]

theorem appL_other (n : Nat → Option Nat) (as : List NAct) (p : Nat) (hp : ∀ a ∈ as, p ∉ a.paths) :
    appL n as p = n p := by
  induction as generalizing n with
  | nil => rfl
  | cons a as ih =>
    simp only [appL]
    rw [ih _ (fun b hb => hp b (List.mem_cons_of_mem _ hb)), app_other a n p (hp a List.mem_cons_self)]

/-- **FA-NS(e) remount** (Fix 97). After a remount of `φ` that does not alter names, every path in a
directory on `φ` is visibly what it is durably. -/
theorem ns_remount6 (s : NsSt) (φ p : Nat) (hp : fsOf (dirOf p) = φ) :
    visNs (nstep dirOf fsOf s (.remount φ)).1 p = (nstep dirOf fsOf s (.remount φ)).1.dns p := by
  simp only [nstep, visNs]
  apply appL_other
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  have hx' := (List.mem_filter.1 hx).2
  intro hpx
  simp only [decide_eq_true_eq] at hx'
  exact hx' (List.mem_map.2 ⟨p, hpx, hp⟩)

/-- **FA-NS(a), "if" (Fix 104).** After an I/O failure affected a namespace action in `d`, and until a
remount, `dsync(d)` reports `err`. -/
theorem dsync_err_if6 {s s1 : NsSt} {es : List NEv} (a : NAct) (d : Nat) (hd : d ∈ a.paths.map dirOf)
    (hr : NRun dirOf fsOf (nstep dirOf fsOf s (.actFail a)).1 es s1)
    (hnr : ∀ e ∈ es, e ≠ .remount (fsOf d)) : (nstep dirOf fsOf s1 (.dsync d)).2 = some false := by
  have h0 : (nstep dirOf fsOf s (.actFail a)).1.err (fsOf d) = true := by
    simp only [nstep]
    rw [if_pos]
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd
    exact List.mem_map.2 ⟨p, hp, rfl⟩
  exact (ns_sticky6 hr h0 hnr).2.1 d rfl

/-- **FA-NS(a), "only if" (Fix 104).** If `dsync(d)` reports `err`, then an I/O failure occurred on
`d`'s file system since its last remount (or before the run, with no remount since). -/
theorem dsync_err_only_if6 {s s1 : NsSt} {es : List NEv} (hr : NRun dirOf fsOf s es s1) (d : Nat)
    (herr : (nstep dirOf fsOf s1 (.dsync d)).2 = some false) :
    (s.err (fsOf d) = true ∧ ∀ e ∈ es, e ≠ .remount (fsOf d)) ∨
      ∃ es1 e es2, es = es1 ++ e :: es2 ∧ FailOn dirOf fsOf (fsOf d) e ∧ ∀ e' ∈ es2, e' ≠ .remount (fsOf d) := by
  have h1 : s1.err (fsOf d) = true := by
    simp only [nstep] at herr; split at herr
    · assumption
    · cases herr
  generalize fsOf d = φ at h1 ⊢
  clear herr
  induction hr with
  | nil => exact Or.inl ⟨h1, fun e he => by cases he⟩
  | @cons s s' e es _ _ ih =>
    rcases ih h1 with ⟨h2, h3⟩ | ⟨es1, e', es2, rfl, hf, hn⟩
    · by_cases hF : FailOn dirOf fsOf φ e
      · exact Or.inr ⟨[], e, es, rfl, hF, h3⟩
      · have hne : e ≠ .remount φ := by
          rintro rfl; simp [nstep] at h2
        left
        refine ⟨?_, fun e' he' => ?_⟩
        · cases e with
          | act a => simp only [nstep] at h2; split at h2 <;> exact h2
          | actFail a =>
            simp only [nstep] at h2; split at h2
            · next hc => exact absurd hc hF
            · exact h2
          | dsync d' => simp only [nstep] at h2; split at h2 <;> exact h2
          | dsyncFail d' =>
            have hne' : φ ≠ fsOf d' := fun e => hF e.symm
            simpa [nstep, setF_other _ _ hne'] using h2
          | crashProc => exact h2
          | crashPower A => exact h2
          | remount ψ =>
            have : φ ≠ ψ := fun e => hne (e ▸ rfl)
            simpa [nstep, setF_other _ _ this] using h2
        · rcases List.mem_cons.1 he' with rfl | he'
          · exact hne
          · exact h3 e' he'
    · exact Or.inr ⟨e :: es1, e', es2, rfl, hf, hn⟩

end Inv

end Quintessence.C6.P
