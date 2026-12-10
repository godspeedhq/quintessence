import Quintessence.Spec

/-!
# Stage 1: programs over a foundation's primitives

Status: **Definition** (plus small machine-checked lemmas).

A *foundation* is presented as a `Spec` whose `Op` are its designated
**primitive operations** and whose `Obs` are its **primitive observations**.
Source operations are translated to `Prog F`: finite trees whose nodes are

* `skip`  – finish successfully;
* `abort` – fail (the whole program is rolled back: execution is atomic);
* `act p k` – execute primitive `p`; if it fails the program fails;
* `test qs c kt kf` – make the primitive observations `qs`, then branch on the
  single bit `c (results)`;
* `read qs f` – make the primitive observations `qs` and continue with an
  *arbitrary* program computed from the results.

`read` is the formal counterpart of R1-X2 ("client-side τ"): it lets arbitrary
(meta-level) computation choose the continuation, and so the next primitive's
argument. Mechanism classes decide whether it is permitted (`NoRead`).
Programs are executed by the *core*, atomically: `exec` returns `none` on any
failure and only then is a state committed (see `execIn` in
`Stage1/Accommodation.lean`).
-/

namespace Quintessence
namespace Stage1

/-- Programs over the primitives of foundation `F`. -/
inductive Prog (F : Spec) : Type where
  | skip : Prog F
  | abort : Prog F
  | act : F.Op → Prog F → Prog F
  | test : List F.Obs → (List F.Out → Bool) → Prog F → Prog F → Prog F
  | read : List F.Obs → (List F.Out → Prog F) → Prog F

/-- Results of a list of primitive observations. -/
def obsAll (F : Spec) (t : F.State) (qs : List F.Obs) : List F.Out :=
  qs.map (F.observe t)

namespace Prog

variable {F : Spec}

/-- Atomic execution semantics (deterministic, all-or-nothing). -/
def exec : Prog F → F.State → Option F.State
  | skip, t => some t
  | abort, _ => none
  | act p k, t =>
    match F.step t p with
    | none => none
    | some t' => exec k t'
  | test qs c kt kf, t => if c (obsAll F t qs) then exec kt t else exec kf t
  | read qs f, t => exec (f (obsAll F t qs)) t

/-- Sequential composition: run `p`, then `q` from each successful leaf. -/
def seq : Prog F → Prog F → Prog F
  | skip, q => q
  | abort, _ => abort
  | act p k, q => act p (seq k q)
  | test qs c kt kf, q => test qs c (seq kt q) (seq kf q)
  | read qs f, q => read qs (fun x => seq (f x) q)

/-- The program contains no data-dependent continuation (`read`). Such a
program is a finite decision tree over primitives fixed in its text. -/
def NoRead : Prog F → Prop
  | skip => True
  | abort => True
  | act _ k => NoRead k
  | test _ _ kt kf => NoRead kt ∧ NoRead kf
  | read _ _ => False

/-- Worst-case number of primitive actions and tests on any path. `read`
nodes are given depth `0`; this is meaningful only for `NoRead` programs,
which is how `Bounded` uses it. -/
def depth : Prog F → Nat
  | skip => 0
  | abort => 0
  | act _ k => depth k + 1
  | test _ _ kt kf => max (depth kt) (depth kf) + 1
  | read _ _ => 0

/-- Every test/read makes at most `w` primitive observations. -/
def Width (w : Nat) : Prog F → Prop
  | skip => True
  | abort => True
  | act _ k => Width w k
  | test qs _ kt kf => qs.length ≤ w ∧ Width w kt ∧ Width w kf
  | read qs f => qs.length ≤ w ∧ ∀ x, Width w (f x)

/-- The explicit cost bound used by `Mech.bounded k`: read-free, at most `k`
primitive steps on any path, at most `k` primitive observations per test. -/
def Bounded (k : Nat) (p : Prog F) : Prop :=
  NoRead p ∧ depth p ≤ k ∧ Width k p

theorem exec_seq (p q : Prog F) (t : F.State) :
    (seq p q).exec t = (p.exec t).bind q.exec := by
  induction p generalizing t with
  | skip => rfl
  | abort => rfl
  | act a k ih =>
    simp only [seq, exec]
    cases F.step t a with
    | none => rfl
    | some t' => exact ih t'
  | test qs c kt kf ih1 ih2 =>
    simp only [seq, exec]
    split <;> simp_all
  | read qs f ih => exact ih _ t

theorem noRead_seq {p q : Prog F} (hp : p.NoRead) (hq : q.NoRead) :
    (seq p q).NoRead := by
  induction p with
  | skip => exact hq
  | abort => trivial
  | act a k ih => exact ih hp
  | test qs c kt kf ih1 ih2 => exact ⟨ih1 hp.1, ih2 hp.2⟩
  | read qs f _ => exact absurd hp id

theorem depth_seq (p q : Prog F) : (seq p q).depth ≤ p.depth + q.depth := by
  induction p with
  | skip => simp [seq, depth]
  | abort => simp [seq, depth]
  | act a k ih => simp only [seq, depth]; omega
  | test qs c kt kf ih1 ih2 => simp only [seq, depth]; omega
  | read qs f _ => simp [seq, depth]

theorem width_seq {w : Nat} {p q : Prog F} (hp : p.Width w) (hq : q.Width w) :
    (seq p q).Width w := by
  induction p with
  | skip => exact hq
  | abort => trivial
  | act a k ih => exact ih hp
  | test qs c kt kf ih1 ih2 => exact ⟨hp.1, ih1 hp.2.1, ih2 hp.2.2⟩
  | read qs f ih => exact ⟨hp.1, fun x => ih x (hp.2 x)⟩

theorem width_mono {w w' : Nat} (h : w ≤ w') {p : Prog F} (hp : p.Width w) :
    p.Width w' := by
  induction p with
  | skip => trivial
  | abort => trivial
  | act a k ih => exact ih hp
  | test qs c kt kf ih1 ih2 => exact ⟨Nat.le_trans hp.1 h, ih1 hp.2.1, ih2 hp.2.2⟩
  | read qs f ih => exact ⟨Nat.le_trans hp.1 h, fun x => ih x (hp.2 x)⟩

end Prog

end Stage1
end Quintessence
