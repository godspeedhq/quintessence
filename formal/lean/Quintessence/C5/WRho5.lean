import Quintessence.C5.Core
import Quintessence.C5.MIn
import Quintessence.C45Cost.Defs

/-!
# RC-26: `w_ρ` existence on C-5's word-size model (FS-12.3 with W-4 and R15 X-4)

Status: **Machine-checked** (phase 11). Spec: `foundations/candidates/C-5.4.md` FS-12.3 (C-5.3 W-4:
`T_R^{(w)}(ρ) := max_P Σ_t time_R^{(w)}(ρ_P, t)`, one definition; C-5.4 R15 X-4: antitonicity for
annotated references only, Fix 39's membership condition read with `max_P` for other members),
FS-12.5 ("Set inputs"), M-7, NO-8. C-4.12 originals: `C45Cost/Defs.lean` (`SArg`, `bitsRun`,
`RefModel`, `TR`, `Xw`, `fitsW`, `wRep`, `wRep_spec`, `Antitone`).

C-5's model of the cost driver (the part FS-12.3 reads):

* `SArg5`/`SStep5`/`SRun5` — S-runs whose value arguments are C-5 spec values `CVal` (atoms,
  `Set`, `Seq`, `Map`); `bitsRun5` — `|ρ|_bits`, a value argument costing `cells₆₄(in(v))` (M-in, so
  a collection counts its tuples, FS-1.4);
* `PRefModel` — a reference indexed by word size **and presentation**: `pres ρ` is the finite,
  non-empty list of presentations of ρ (one per listing of its `Set`/`Map` components), `exec w P ρ`
  the per-step charges when every step is presented by `P`;
* **`TR5 R ρ w := max_P TR(ρ, P, w)`** (W-4's only `T_R`), `Xw5`, `fitsW5`, **`wRep5`** (least
  `w ≥ 1` with `2 + |ρ|_bits + T_R^{(w)}(ρ) ≤ 2^w`);
* **`TR5_antitone`** — for an annotated reference (each per-presentation total antitone, Fix 60) the
  maximum is antitone (NO-8);
* **`wRep5_spec`** — then `w_ρ` exists and is the least fitting word size (C-4.12 `wRep_spec`);
* **`wRep5_spec_fix39`** — for any member satisfying Fix 39's membership condition (some `w ≥ 1`
  fits, with `max_P`), `w_ρ` exists and is the least such `w` (no antitonicity);
* `TR5_single` — with one presentation `T_R` is C-4.12's per-run total (W-4's "identical on runs
  with one presentation");
* **`x4_narrowing`** — R15 X-4's narrowing is real: a concrete non-antitone reference with two
  presentations, each of which fits at some word size, while the maximum fits at none (so it is not
  in 𝓡(S) under C-5.4).
-/

set_option linter.unusedVariables false

namespace Quintessence.C5.WRho

open Quintessence.C45Cost (StepCharge firstFrom firstFrom_spec ERef)

/-! ## S-runs with collection arguments -/

inductive SArg5 where
  | val (v : CVal)
  | ent (r : ERef)

structure SStep5 where
  op : Nat
  args : List SArg5

abbrev SRun5 := List SStep5

/-- `c(v) := cells₆₄(in(v))` for a value (M-in: a collection counts its tuples); entity
references as C-4.12. -/
def cArg5 : SArg5 → Nat
  | .val v => cellsA 64 (inC v)
  | .ent (.ret _ path) => 2 + path.length
  | .ent (.init _) => 1
  | .ent (.fresh _) => 1

def stepBits5 (s : SStep5) : Nat := 2 + (s.args.map cArg5).sum

/-- `|ρ|_bits := 64·Σ_t (2 + Σ_a c(a))`. -/
def bitsRun5 (ρ : SRun5) : Nat := 64 * (ρ.map stepBits5).sum

/-! ## References with presentations; the single `T_R^{(w)}` -/

/-- A reference indexed by word size and presentation (`Pr` the presentations). -/
structure PRefModel (Pr : Type) where
  pres : SRun5 → List Pr
  pres_ne : ∀ ρ, pres ρ ≠ []
  exec : Nat → Pr → SRun5 → List StepCharge

variable {Pr : Type}

/-- The per-presentation total `T_R^{(w)}(ρ, P) := Σ_t time_R^{(w)}(ρ_P, t)`. -/
def TRP (R : PRefModel Pr) (ρ : SRun5) (P : Pr) (w : Nat) : Nat := ((R.exec w P ρ).map StepCharge.time).sum

def maxL : List Nat → Nat
  | [] => 0
  | x :: l => max x (maxL l)

/-- **W-4: `T_R^{(w)}(ρ) := max_P T_R^{(w)}(ρ, P)`** (the only definition). -/
def TR5 (R : PRefModel Pr) (ρ : SRun5) (w : Nat) : Nat := maxL ((R.pres ρ).map (fun P => TRP R ρ P w))

def Xw5 (R : PRefModel Pr) (ρ : SRun5) (w : Nat) : Nat := 2 + bitsRun5 ρ + TR5 R ρ w

def fitsW5 (R : PRefModel Pr) (ρ : SRun5) (w : Nat) : Bool := decide (Xw5 R ρ w ≤ 2 ^ w)

/-- Fix 39's membership condition, read with `max_P` (R15 X-4): on this run some `w ≥ 1` fits. -/
def Fix39 (R : PRefModel Pr) (ρ : SRun5) : Prop := ∃ w, 1 ≤ w ∧ Xw5 R ρ w ≤ 2 ^ w

/-- Fix 60: every per-presentation total is non-increasing in `w` (annotated references). -/
def AntitoneP (R : PRefModel Pr) : Prop :=
  ∀ ρ P, P ∈ R.pres ρ → ∀ w w', 1 ≤ w → w ≤ w' → TRP R ρ P w' ≤ TRP R ρ P w

/-- The search bound: the least fitting word size is below `B`. -/
def wRep5 (R : PRefModel Pr) (ρ : SRun5) (B : Nat) : Nat := firstFrom (fitsW5 R ρ) B 1

theorem maxL_mono {f g : Pr → Nat} : ∀ (l : List Pr), (∀ P ∈ l, f P ≤ g P) → maxL (l.map f) ≤ maxL (l.map g)
  | [], _ => Nat.le_refl _
  | P :: l, h => by
    simp only [List.map_cons, maxL]
    have h1 := h P List.mem_cons_self
    have h2 := maxL_mono l (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))
    omega

theorem le_maxL : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ maxL l
  | [], _, h => by cases h
  | y :: l, x, h => by
    simp only [maxL]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := le_maxL h; omega

/-- **NO-8 / Fix 60: the maximum over presentations is antitone** for an annotated reference. -/
theorem TR5_antitone (R : PRefModel Pr) (hR : AntitoneP R) (ρ : SRun5) {w w' : Nat} (h1 : 1 ≤ w)
    (h : w ≤ w') : TR5 R ρ w' ≤ TR5 R ρ w :=
  maxL_mono (R.pres ρ) (fun P hP => hR ρ P hP w w' h1 h)

/-- **`w_ρ` exists for every member satisfying Fix 39 (read with `max_P`)**: the least `w ≥ 1`
with `2 + |ρ|_bits + T_R^{(w)}(ρ) ≤ 2^w`. No antitonicity is needed. -/
theorem wRep5_spec_fix39 (R : PRefModel Pr) (ρ : SRun5) {w₀ : Nat} (h1 : 1 ≤ w₀) (hw : Xw5 R ρ w₀ ≤ 2 ^ w₀) :
    1 ≤ wRep5 R ρ w₀ ∧ Xw5 R ρ (wRep5 R ρ w₀) ≤ 2 ^ wRep5 R ρ w₀ ∧
      ∀ v, 1 ≤ v → v < wRep5 R ρ w₀ → ¬ Xw5 R ρ v ≤ 2 ^ v := by
  have hex : ∃ v, 1 ≤ v ∧ v ≤ 1 + w₀ ∧ fitsW5 R ρ v = true :=
    ⟨w₀, h1, by omega, by simp [fitsW5, hw]⟩
  obtain ⟨a, b, c⟩ := firstFrom_spec (fitsW5 R ρ) w₀ 1 hex
  unfold wRep5
  refine ⟨b, by simpa [fitsW5] using a, fun v hv1 hv2 => ?_⟩
  have := c v hv1 hv2
  simpa [fitsW5] using this

/-- An annotated reference satisfies Fix 39 on every run (at `w = Xw5 R ρ 1`). -/
theorem fix39_of_antitone (R : PRefModel Pr) (hR : AntitoneP R) (ρ : SRun5) :
    1 ≤ Xw5 R ρ 1 ∧ Xw5 R ρ (Xw5 R ρ 1) ≤ 2 ^ Xw5 R ρ 1 := by
  have hpos : 1 ≤ Xw5 R ρ 1 := by unfold Xw5; omega
  refine ⟨hpos, ?_⟩
  have h1 : TR5 R ρ (Xw5 R ρ 1) ≤ TR5 R ρ 1 := TR5_antitone R hR ρ (Nat.le_refl _) hpos
  have h2 : Xw5 R ρ 1 < 2 ^ Xw5 R ρ 1 := Nat.lt_two_pow_self
  unfold Xw5 at *
  omega

/-- **RC-26: `w_ρ` exists for every annotated reference** (C-4.12 `wRep_spec`, with W-4's `max_P`):
the least `w ≥ 1` with `2 + |ρ|_bits + max_P T_R^{(w)}(ρ, P) ≤ 2^w`. -/
theorem wRep5_spec (R : PRefModel Pr) (hR : AntitoneP R) (ρ : SRun5) :
    1 ≤ wRep5 R ρ (Xw5 R ρ 1) ∧ Xw5 R ρ (wRep5 R ρ (Xw5 R ρ 1)) ≤ 2 ^ wRep5 R ρ (Xw5 R ρ 1) ∧
      ∀ v, 1 ≤ v → v < wRep5 R ρ (Xw5 R ρ 1) → ¬ Xw5 R ρ v ≤ 2 ^ v :=
  let h := fix39_of_antitone R hR ρ
  wRep5_spec_fix39 R ρ h.1 h.2

/-- The least fitting word size is unique (any two "least" witnesses agree). -/
theorem wRep5_unique (R : PRefModel Pr) (ρ : SRun5) {w w' : Nat}
    (h : 1 ≤ w ∧ Xw5 R ρ w ≤ 2 ^ w ∧ ∀ v, 1 ≤ v → v < w → ¬ Xw5 R ρ v ≤ 2 ^ v)
    (h' : 1 ≤ w' ∧ Xw5 R ρ w' ≤ 2 ^ w' ∧ ∀ v, 1 ≤ v → v < w' → ¬ Xw5 R ρ v ≤ 2 ^ v) : w = w' := by
  rcases Nat.lt_trichotomy w w' with hl | he | hl
  · exact absurd h.2.1 (h'.2.2 w h.1 hl)
  · exact he
  · exact absurd h'.2.1 (h.2.2 w' h'.1 hl)

/-- **W-4, one presentation**: `T_R^{(w)}(ρ)` is the per-run total (C-4.12's `TR`). -/
theorem TR5_single (R : PRefModel Pr) (ρ : SRun5) (P : Pr) (h : R.pres ρ = [P]) (w : Nat) :
    TR5 R ρ w = ((R.exec w P ρ).map StepCharge.time).sum := by
  simp [TR5, h, maxL, TRP]

/-- Every presentation's total is at most `T_R^{(w)}`. -/
theorem TRP_le_TR5 (R : PRefModel Pr) (ρ : SRun5) {P : Pr} (hP : P ∈ R.pres ρ) (w : Nat) :
    TRP R ρ P w ≤ TR5 R ρ w :=
  le_maxL (List.mem_map.2 ⟨P, hP, rfl⟩)

/-! ## R15 X-4: the narrowing of 𝓡(S) is real -/

/-- A non-antitone reference whose two presentations each fit at some word size, while
`max_P` fits at none: presentation `P` costs `0` exactly at its own word size `w_P` (`2` and `3`)
and `2^(w+1)` elsewhere. -/
def RX4' : PRefModel Bool where
  pres _ := [false, true]
  pres_ne _ := by simp
  exec w P _ := [⟨if w = (if P then 3 else 2) then 0 else 2 ^ (w + 1), 0, 0, 0⟩]

/-- **R15 X-4 (machine-checked): Fix 39's condition read with `max_P` is strictly narrower.**
Each presentation alone fits at some `w ≥ 1` (`false` at `w = 2`, `true` at `w = 3`), but no `w ≥ 1`
satisfies `2 + |ρ|_bits + max_P T_R^{(w)}(ρ, P) ≤ 2^w`. -/
theorem x4_narrowing :
    (2 + bitsRun5 [] + TRP RX4' [] false 2 ≤ 2 ^ 2) ∧ (2 + bitsRun5 [] + TRP RX4' [] true 3 ≤ 2 ^ 3) ∧
    ¬ Fix39 RX4' [] := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨w, hw1, hw⟩
  have hge : 2 ^ (w + 1) ≤ TR5 RX4' [] w := by
    by_cases h2 : w = 2
    · subst h2
      exact Nat.le_trans (by simp [TRP, RX4']) (TRP_le_TR5 RX4' [] (P := true) (by simp [RX4']) 2)
    · exact Nat.le_trans (by simp [TRP, RX4', h2]) (TRP_le_TR5 RX4' [] (P := false) (by simp [RX4']) w)
  have : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega
  unfold Xw5 at hw
  have : 0 < 2 ^ w := Nat.two_pow_pos w
  omega

end Quintessence.C5.WRho
