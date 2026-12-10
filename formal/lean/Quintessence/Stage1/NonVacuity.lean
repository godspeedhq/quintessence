import Quintessence.Vacuity
import Quintessence.Stage1.Accommodation

/-!
# Stage 1: non-vacuity of `Acc`, and exactly where F-001's Blob goes

Status: **Machine-checked theorems.**

1. `blob_admitted`: the literal F-001 host `Blob S.State S.Out S.init` *does*
   satisfy `Acc` for every `S`, even under the strictest cost class
   `Mech.bounded 1` and the empty context. Restricting the *mechanisms* alone
   (programs, observation lists, decoders, cost) cannot exclude a foundation
   whose **primitive set** is unrestricted: Blob's primitives already are the
   structure's operations. Exclusion must come from the foundation's
   primitives, and the theorems below say exactly how.
2. `counter_needs_orbit` (any `F`, `M`, `Γ`): if `F` accommodates the counter
   (`Counter`: `incr`, `get`), some *permitted* program has a total, injective
   orbit from `F.init` under `execIn Γ`.
3. `oblivious_excludes_counter`: if every primitive of `F` is *oblivious*
   (its successful result does not depend on the pre-state, i.e. it is a
   constant write) and `M` permits only read-free programs, then **no**
   translation, representation or decoder accommodates `Counter`, in any
   context. `constReg_excludes_counter` instantiates this for a register host,
   which is exactly Blob with its primitives restricted to constant functions.
4. `client_read_accommodates`: the *same* register host accommodates
   `RegF f` (`v := f v`) for **every** `f : Nat → Nat` once data-dependent
   continuations (`read`, R1-X2's client-side τ) are permitted. So read-freeness
   is load-bearing.
5. `blobP_counter_iff`: for Blob over `Nat` with primitive set restricted to a
   predicate `P` (and observations left unrestricted), under read-free
   mechanisms in the empty context:
   `Counter` is accommodated **iff** some read-free program over `P`-primitives
   has a total injective orbit from `0`. This is the precise exclusion
   condition for (restricted) Blob on this structure.
   `blobP_const_excluded` and `blobP_succ_admitted` are its two ends.
-/

namespace Quintessence
namespace Stage1

open Prog

/-! ## Structures -/

/-- A single `Nat` register with one operation `v := f v` and observation `get`. -/
abbrev RegF (f : Nat → Nat) : Spec where
  State := Nat
  Op := Unit
  Obs := Unit
  Out := Nat
  init := 0
  step s _ := some (f s)
  observe s _ := s
  inv _ := True

/-- The counter: `incr`, `get`. -/
abbrev Counter : Spec := RegF Nat.succ

/-! ## 1. Blob is admitted -/

/-- One Blob primitive: the structure's own step function. -/
def blobProg (S : Spec) (o : S.Op) : Prog (Blob S.State S.Out S.init) :=
  .act (fun s => S.step s o) .skip

theorem blob_exec (S : Spec) (o : S.Op) (t : S.State) :
    execIn (F := Blob S.State S.Out S.init) [] (blobProg S o) t = S.step t o := by
  refine (execIn_nil _ _).trans ?_
  cases h : S.step t o <;> simp [blobProg, Prog.exec, Blob, h]

/-- **Theorem (definition admits Blob).** The F-001 host satisfies Stage-1
accommodation of every structure, with one primitive per operation, one
primitive observation per observation, and the empty context. -/
def blob_admitted (S : Spec) :
    Acc (Blob S.State S.Out S.init) (Mech.bounded _ 1) [] S where
  tr :=
    { opMap := blobProg S
      obsMap := fun q => [fun s => S.observe s q]
      dec := fun q outs => outs.headD (S.observe S.init q) }
  R := Eq
  admits :=
    ⟨fun _ => ⟨trivial, (by decide : 1 ≤ 1), trivial⟩,
     fun _ => (by decide : 1 ≤ 1), fun _ => trivial⟩
  sim := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro s t o h; cases h
      have := blob_exec S o s
      show _ ↔ (execIn [] (blobProg S o) s).isNone = true
      rw [this]; exact Iff.rfl
    · intro s t o s' t' h hs ht; cases h
      have := blob_exec S o s
      change execIn [] (blobProg S o) s = some t' at ht
      rw [this, hs] at ht
      exact Option.some.inj ht
    · intro s t q h; cases h; rfl

/-! ## 2. A necessary condition for accommodating the counter -/

/-- Iterating a program from the host's initial state. -/
def orbit {F : Spec} (Γ : Ctx F) (p : Prog F) : Nat → Option F.State
  | 0 => some F.init
  | n + 1 => (orbit Γ p n).bind (execIn Γ p)

/-- The orbit is defined everywhere and never revisits a state. -/
def InjOrbit {F : Spec} (Γ : Ctx F) (p : Prog F) : Prop :=
  (∀ n, (orbit Γ p n).isSome) ∧
    ∀ m n t, orbit Γ p m = some t → orbit Γ p n = some t → m = n

theorem counter_traj {F : Spec} {M : Mech F} {Γ : Ctx F} (A : Acc F M Γ Counter) :
    ∀ n : Nat, ∃ t, orbit Γ (A.tr.opMap ()) n = some t ∧ A.R n t := by
  intro n
  induction n with
  | zero => exact ⟨F.init, rfl, A.sim.init_rel⟩
  | succ n ih =>
    obtain ⟨t, ht, hR⟩ := ih
    have hf := A.sim.step_fail n t () hR
    have hs : Counter.step n () = some (n + 1) := rfl
    rw [hs] at hf
    cases he : execIn Γ (A.tr.opMap ()) t with
    | none => rw [he] at hf; exact absurd (hf.mpr rfl) Bool.false_ne_true
    | some t' =>
      refine ⟨t', ?_, A.sim.step_rel n t () (n + 1) t' hR hs he⟩
      show (orbit Γ (A.tr.opMap ()) n).bind _ = _
      rw [ht]; exact he

/-- Decoded `get` of a related host state is the counter value. -/
theorem counter_get {F : Spec} {M : Mech F} {Γ : Ctx F} (A : Acc F M Γ Counter)
    {n : Nat} {t : F.State} (hR : A.R n t) :
    A.tr.dec () (obsAll F t (A.tr.obsMap ())) = n :=
  A.sim.obs_rel n t () hR

/-- **Theorem (necessary condition).** -/
theorem counter_needs_orbit {F : Spec} {M : Mech F} {Γ : Ctx F}
    (h : Nonempty (Acc F M Γ Counter)) :
    ∃ p, M.progOK p ∧ InjOrbit Γ p := by
  obtain ⟨A⟩ := h
  refine ⟨A.tr.opMap (), A.admits.ops (), ?_, ?_⟩
  · intro n
    obtain ⟨t, ht, _⟩ := counter_traj A n
    rw [ht]; rfl
  · intro m n t hm hn
    obtain ⟨tm, htm, hRm⟩ := counter_traj A m
    obtain ⟨tn, htn, hRn⟩ := counter_traj A n
    rw [hm] at htm; cases htm
    rw [hn] at htn; cases htn
    exact (counter_get A hRm).symm.trans (counter_get A hRn)

/-! ## 3. Oblivious primitives exclude the counter -/

/-- The constants a read-free program can write, given each primitive's
constant result `c`. -/
def targets {F : Spec} (c : F.Op → F.State) : Prog F → List F.State
  | .act p k => c p :: targets c k
  | .test _ _ kt kf => targets c kt ++ targets c kf
  | _ => []

theorem exec_oblivious {F : Spec} (c : F.Op → F.State)
    (hc : ∀ p t t', F.step t p = some t' → t' = c p) :
    ∀ (P : Prog F), P.NoRead → ∀ t t', P.exec t = some t' →
      t' = t ∨ t' ∈ targets c P := by
  intro P
  induction P with
  | skip => intro _ t t' h; cases h; exact Or.inl rfl
  | abort => intro _ t t' h; cases h
  | act p k ih =>
    intro hn t t' h
    simp only [Prog.exec] at h
    cases hs : F.step t p with
    | none => rw [hs] at h; cases h
    | some t1 =>
      rw [hs] at h
      have h1 := hc p t t1 hs
      rcases ih hn t1 t' h with h2 | h2
      · exact Or.inr (by rw [h2, h1]; exact List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ h2)
  | test qs cnd kt kf ih1 ih2 =>
    intro hn t t' h
    simp only [Prog.exec] at h
    split at h
    · rcases ih1 hn.1 t t' h with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (List.mem_append_left _ h2)
    · rcases ih2 hn.2 t t' h with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (List.mem_append_right _ h2)
  | read qs f _ => intro hn; exact absurd hn id

theorem le_sum_of_mem {α : Type} (g : α → Nat) :
    ∀ (L : List α) (x : α), x ∈ L → g x ≤ (L.map g).sum := by
  intro L
  induction L with
  | nil => intro x h; cases h
  | cons a L ih =>
    intro x h
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with h | h
    · subst h; omega
    · have := ih x h; omega

/-- **Theorem (non-vacuity).** A foundation whose primitives are all oblivious
cannot accommodate the counter with read-free programs, in any context, with
any representation relation and any decoder. -/
theorem oblivious_excludes_counter {F : Spec} (c : F.Op → F.State)
    (hc : ∀ p t t', F.step t p = some t' → t' = c p)
    (M : Mech F) (hM : ∀ p, M.progOK p → p.NoRead) (Γ : Ctx F) :
    ¬ Nonempty (Acc F M Γ Counter) := by
  intro ⟨A⟩
  let P := A.tr.opMap ()
  let g : F.State → Nat := fun t => A.tr.dec () (obsAll F t (A.tr.obsMap ()))
  let N := ((targets c P).map g).sum
  obtain ⟨t0, ht0, hR0⟩ := counter_traj A N
  obtain ⟨t1, ht1, hR1⟩ := counter_traj A (N + 1)
  have hstep : execIn Γ P t0 = some t1 := by
    have : orbit Γ P (N + 1) = (orbit Γ P N).bind (execIn Γ P) := rfl
    rw [this, ht0] at ht1; exact ht1
  have g0 : g t0 = N := counter_get A hR0
  have g1 : g t1 = N + 1 := counter_get A hR1
  rcases exec_oblivious c hc P (hM P (A.admits.ops ())) t0 t1 (exec_of_execIn hstep)
    with h | h
  · rw [h] at g1; omega
  · have := le_sum_of_mem g (targets c P) t1 h
    omega

/-- A register whose primitives are constant writes `set c` (equivalently:
F-001's Blob over `Nat` with primitives restricted to constant functions). -/
abbrev ConstReg : Spec where
  State := Nat
  Op := Nat
  Obs := Unit
  Out := Nat
  init := 0
  step _ c := some c
  observe t _ := t
  inv _ := True

/-- **Theorem.** `ConstReg` does not accommodate `Counter` under read-free
mechanisms (in particular under any `Mech.bounded k`), in any context. -/
theorem constReg_excludes_counter (Γ : Ctx ConstReg) :
    ¬ Nonempty (Acc ConstReg (Mech.readFree _) Γ Counter) :=
  oblivious_excludes_counter (F := ConstReg) id
    (fun p _ t' (h : some p = some t') => (Option.some.inj h).symm) _ (fun _ h => h) Γ

theorem constReg_bounded_excludes_counter (k : Nat) (Γ : Ctx ConstReg) :
    ¬ Nonempty (Acc ConstReg (Mech.bounded _ k) Γ Counter) :=
  oblivious_excludes_counter (F := ConstReg) id
    (fun p _ t' (h : some p = some t') => (Option.some.inj h).symm) (Mech.bounded ConstReg k)
    (fun _ h => h.1) Γ

/-! ## 4. R1-X2: data-dependent continuations restore vacuity -/

/-- The client-style program: read the register, write `f` of it. -/
def clientProg (f : Nat → Nat) : Prog ConstReg :=
  .read [()] (fun outs => .act (f (outs.headD 0)) .skip)

theorem clientProg_exec (f : Nat → Nat) (t : Nat) :
    execIn (F := ConstReg) [] (clientProg f) t = some (f t) :=
  (execIn_nil _ _).trans rfl

/-- **Theorem (R1-X2 formalised).** With `read` permitted, the constant-write
register accommodates `v := f v` for every function `f`, computable or not. -/
def client_read_accommodates (f : Nat → Nat) :
    Acc ConstReg (Mech.client _) [] (RegF f) where
  tr :=
    { opMap := fun _ => clientProg f
      obsMap := fun _ => [()]
      dec := fun _ outs => outs.headD 0 }
  R := fun s t => s = t
  admits := ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
  sim := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro s t o h
      show (some (f s)).isNone = true ↔ (execIn [] (clientProg f) t).isNone = true
      rw [clientProg_exec]; simp
    · intro s t o s' t' h hs ht
      change execIn [] (clientProg f) t = some t' at ht
      rw [clientProg_exec] at ht
      change some (f s) = some s' at hs
      rw [h] at hs
      exact (Option.some.inj hs).symm.trans (Option.some.inj ht)
    · intro s t q h
      show t = s
      exact h.symm

/-- The counter is the case `f = succ`. -/
def client_read_counter : Acc ConstReg (Mech.client _) [] Counter :=
  client_read_accommodates Nat.succ

/-! ## 5. Exact exclusion criterion for restricted Blob -/

/-- Blob over `Nat` with primitive operations restricted to `P`; primitive
observations are left unrestricted (all functions `Nat → Nat`). -/
abbrev BlobP (P : (Nat → Option Nat) → Prop) : Spec where
  State := Nat
  Op := {f : Nat → Option Nat // P f}
  Obs := Nat → Nat
  Out := Nat
  init := 0
  step t f := f.1 t
  observe t q := q t
  inv _ := True

open Classical in
/-- Orbit index of a state (classical; 0 off the orbit). -/
noncomputable def orbitIdx {P : (Nat → Option Nat) → Prop} (p : Prog (BlobP P))
    (t : Nat) : Nat :=
  if h : ∃ n, orbit (F := BlobP P) [] p n = some t then Classical.choose h else 0

theorem orbitIdx_spec {P : (Nat → Option Nat) → Prop} {p : Prog (BlobP P)}
    (hinj : InjOrbit [] p) {n t : Nat} (h : orbit (F := BlobP P) [] p n = some t) :
    orbitIdx p t = n := by
  have hex : ∃ n, orbit (F := BlobP P) [] p n = some t := ⟨n, h⟩
  unfold orbitIdx
  split
  · next h' => exact hinj.2 _ _ t (Classical.choose_spec h') h
  · next h' => exact absurd hex h'

/-- **Theorem (precise exclusion condition for restricted Blob).** -/
theorem blobP_counter_iff (P : (Nat → Option Nat) → Prop) :
    Nonempty (Acc (BlobP P) (Mech.readFree _) [] Counter) ↔
      ∃ p : Prog (BlobP P), p.NoRead ∧ InjOrbit [] p := by
  constructor
  · intro h; exact counter_needs_orbit h
  · intro ⟨p, hp, hinj⟩
    refine ⟨{
      tr := { opMap := fun _ => p
              obsMap := fun _ => [orbitIdx p]
              dec := fun _ outs => outs.headD 0 }
      R := fun n t => orbit (F := BlobP P) [] p n = some t
      admits := ⟨fun _ => hp, fun _ => trivial, fun _ => trivial⟩
      sim := ⟨rfl, ?_, ?_, ?_⟩ }⟩
    · intro n t o hR
      have hs : Counter.step n o = some (n + 1) := rfl
      rw [hs]
      have hsome := hinj.1 (n + 1)
      have : orbit (F := BlobP P) [] p (n + 1) = execIn [] p t := by
        show (orbit [] p n).bind _ = _
        rw [hR]; rfl
      rw [this] at hsome
      change _ ↔ (execIn [] p t).isNone = true
      cases he : execIn [] p t with
      | none => rw [he] at hsome; cases hsome
      | some _ => simp
    · intro n t o n' t' hR hs ht
      change some (n + 1) = some n' at hs
      cases hs
      show (orbit [] p n).bind _ = _
      rw [hR]; exact ht
    · intro n t q hR
      exact orbitIdx_spec hinj hR

/-- Constant primitives (Blob restricted to constant writes) are excluded. -/
def ConstFn (f : Nat → Option Nat) : Prop := ∃ c, ∀ n, f n = some c

theorem blobP_const_excluded (Γ : Ctx (BlobP ConstFn)) :
    ¬ Nonempty (Acc (BlobP ConstFn) (Mech.readFree _) Γ Counter) := by
  refine oblivious_excludes_counter (F := BlobP ConstFn) (fun f => (f.1 0).getD 0) ?_
    _ (fun _ h => h) Γ
  intro f t t' h
  obtain ⟨c, hc⟩ := f.2
  change f.1 t = some t' at h
  show t' = (f.1 0).getD 0
  rw [hc t] at h; rw [hc 0]
  exact (Option.some.inj h).symm

/-- With the successor among the primitives, the counter is admitted. -/
theorem blobP_succ_admitted (P : (Nat → Option Nat) → Prop)
    (hP : P (fun n => some (n + 1))) :
    Nonempty (Acc (BlobP P) (Mech.readFree _) [] Counter) := by
  rw [blobP_counter_iff]
  let p : Prog (BlobP P) := .act ⟨fun n => some (n + 1), hP⟩ .skip
  have horb : ∀ n, orbit (F := BlobP P) [] p n = some n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show (orbit [] p n).bind _ = _
      rw [ih]; rfl
  refine ⟨p, trivial, fun n => by rw [horb]; rfl, ?_⟩
  intro m n t hm hn
  rw [horb] at hm hn
  exact (Option.some.inj hm).trans (Option.some.inj hn).symm

end Stage1
end Quintessence
