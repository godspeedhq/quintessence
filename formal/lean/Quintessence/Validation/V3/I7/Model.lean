/-!
# V3-I7: Homotopy-Class Route Store HRS(s, t, P₀, L) — S-level model

Status: challenge-specific, standalone (does **not** import the C-5 machine). No `sorry`, no
`native_decide`, no new axiom. See `validation/results/round3/V3-I7.md`.

Coordinates are integers here (I7's example uses integer vertices and punctures only; the L₅
template reads rationals as `(num, den)` pairs and cross-multiplies, §2 of the result).

* Words: per segment, the punctures it crosses (ray `x = px`, `y > py`, strictly between the
  segment's x-coordinates), taken in the order of the **x-sorted** puncture list, reversed for a
  −x segment; a letter is `(index, +/−)`; `red` is free reduction with a stack.
* `red_step`, `star_red`, `red_star`: free reduction is invariant under cancelling a pair, and
  every word reduces to `red` of itself by cancellations.
* `red_del_red` (**the homomorphism lemma**): `red (del i (red l)) = red (del i l)`.
* `seq_erase` and `refine_keys` (**PO2**): after `add_puncture`, deleting the new generator from a
  new key and reducing gives the old key, so distinct keys stay distinct.
* `coarsen_key` (**PO3/H1 for `remove_puncture`**): the key under `P ∖ {p}` of a representative is
  `red (del p key)`, a function of the old key; equal keys stay equal.
* `expsum_red`, `rw_self`, `rw_antisymm` (**PO6**).
* `join_perm` (**PO4**, value half): the `Join` value is independent of collision order.
* `ex_*`: I7's example run, by `decide`.
-/

namespace Quintessence.Validation.V3.I7

deriving instance DecidableEq for Except

abbrev Pt := Int × Int
/-- A puncture: insertion index and position. -/
abbrev Punct := Nat × Pt
/-- A letter: puncture index and direction (`true` = +x, i.e. `g`; `false` = `g⁻¹`). -/
abbrev Letter := Nat × Bool

def inv (a : Letter) : Letter := (a.1, !a.2)

@[simp] theorem inv_inv (a : Letter) : inv (inv a) = a := by simp [inv]

/-! ## Geometry (exact, integer arithmetic) -/

/-- Segment `v → w` crosses the upward ray of `p` (strictly between in x, above `p`). -/
def crosses (v w : Pt) (p : Pt) : Bool :=
  let (x1, y1) := v; let (x2, y2) := w; let (px, py) := p
  ((decide (x1 < px) && decide (px < x2)) || (decide (x2 < px) && decide (px < x1))) &&
    decide (0 < ((y1 - py) * (x2 - x1) + (px - x1) * (y2 - y1)) * (x2 - x1))

def letterOf (v w : Pt) (p : Punct) : Option Letter :=
  if crosses v w p.2 then some (p.1, decide (v.1 < w.1)) else none

/-- The crossing letters of one segment, `P` being sorted by x. -/
def segWord (P : List Punct) (v w : Pt) : List Letter :=
  let cs := P.filterMap (letterOf v w)
  if v.1 < w.1 then cs else cs.reverse

def seq (P : List Punct) : List Pt → List Letter
  | v :: w :: rest => segWord P v w ++ seq P (w :: rest)
  | _ => []

/-! ## Free reduction -/

def push (s : List Letter) (x : Letter) : List Letter :=
  match s with
  | y :: s' => if y = inv x then s' else x :: s
  | [] => [x]

def red (l : List Letter) : List Letter := (l.foldl push []).reverse

/-- A stack with no adjacent inverse pair. -/
def Ok : List Letter → Prop
  | y :: z :: s => y ≠ inv z ∧ Ok (z :: s)
  | _ => True

theorem Ok_tail : ∀ {y : Letter} {s : List Letter}, Ok (y :: s) → Ok s
  | _, [], _ => trivial
  | _, _ :: _, h => h.2

theorem push_ok (s : List Letter) (x : Letter) (h : Ok s) : Ok (push s x) := by
  cases s with
  | nil => trivial
  | cons y s' =>
      simp only [push]
      split
      · exact Ok_tail h
      · next hne => exact (⟨fun e => hne (by rw [e, inv_inv]), h⟩ : x ≠ inv y ∧ Ok (y :: s'))

theorem foldl_ok (l : List Letter) : ∀ s, Ok s → Ok (l.foldl push s) := by
  induction l with
  | nil => intro s h; exact h
  | cons x l ih => intro s h; exact ih _ (push_ok s x h)

theorem push_push (s : List Letter) (x : Letter) (h : Ok s) : push (push s x) (inv x) = s := by
  cases s with
  | nil => simp [push]
  | cons y s' =>
      by_cases hy : y = inv x
      · subst hy
        cases s' with
        | nil => simp [push]
        | cons z s'' =>
            have hz : z ≠ x := fun e => h.1 (by rw [e])
            simp [push, hz]
      · simp [push, hy]

/-- One cancellation. -/
def Step (l l' : List Letter) : Prop := ∃ l1 l2 x, l = l1 ++ x :: inv x :: l2 ∧ l' = l1 ++ l2

inductive Star : List Letter → List Letter → Prop
  | refl (l) : Star l l
  | step {a b c} : Step a b → Star b c → Star a c

theorem Star.trans : ∀ {a b c}, Star a b → Star b c → Star a c
  | _, _, _, .refl _, h => h
  | _, _, _, .step s h1, h2 => .step s (Star.trans h1 h2)

theorem red_step {l l' : List Letter} (h : Step l l') : red l = red l' := by
  obtain ⟨l1, l2, x, rfl, rfl⟩ := h
  unfold red
  simp only [List.foldl_append, List.foldl_cons]
  rw [push_push _ _ (foldl_ok l1 [] trivial)]

theorem red_star {l l' : List Letter} (h : Star l l') : red l = red l' := by
  induction h with
  | refl => rfl
  | step s _ ih => exact (red_step s).trans ih

theorem star_fold : ∀ (l s : List Letter), Star (s.reverse ++ l) (l.foldl push s).reverse
  | [], s => by simp; exact .refl _
  | x :: l, s => by
      simp only [List.foldl_cons]
      have ih := star_fold l (push s x)
      cases s with
      | nil => simpa [push] using ih
      | cons y s' =>
          by_cases hy : y = inv x
          · subst hy
            have hp : push (inv x :: s') x = s' := by simp [push]
            rw [hp] at ih ⊢
            refine .step ⟨s'.reverse, l, inv x, ?_, rfl⟩ ih
            simp
          · have hp : push (y :: s') x = x :: y :: s' := by simp [push, hy]
            rw [hp] at ih ⊢
            simpa using ih

theorem star_red (l : List Letter) : Star l (red l) := by
  have h := star_fold l []
  simp only [List.reverse_nil, List.nil_append] at h
  exact h

/-! ## Deleting a generator -/

def del (i : Nat) (l : List Letter) : List Letter := l.filter (fun a => a.1 != i)

theorem del_step {i : Nat} {l l' : List Letter} (h : Step l l') : Star (del i l) (del i l') := by
  obtain ⟨l1, l2, x, rfl, rfl⟩ := h
  by_cases hx : x.1 = i
  · have : del i (l1 ++ x :: inv x :: l2) = del i (l1 ++ l2) := by
      simp [del, List.filter_append, List.filter_cons, inv, hx]
    rw [this]; exact .refl _
  · refine .step ⟨del i l1, del i l2, x, ?_, ?_⟩ (.refl _)
    · simp [del, List.filter_append, List.filter_cons, inv, hx]
    · simp [del, List.filter_append]

theorem del_star {i : Nat} {l l' : List Letter} (h : Star l l') : Star (del i l) (del i l') := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact (del_step s).trans ih

/-- **The homomorphism lemma.** -/
theorem red_del_red (i : Nat) (l : List Letter) : red (del i (red l)) = red (del i l) :=
  (red_star (del_star (star_red l))).symm

/-! ## Puncture lists sorted by x -/

def insX (p : Punct) : List Punct → List Punct
  | [] => [p]
  | q :: P => if p.2.1 < q.2.1 then p :: q :: P else q :: insX p P

def eraseI (i : Nat) (P : List Punct) : List Punct := P.filter (fun q => q.1 != i)

theorem erase_insX (p : Punct) (P : List Punct) (h : ∀ q ∈ P, q.1 ≠ p.1) :
    eraseI p.1 (insX p P) = P := by
  induction P with
  | nil => simp [eraseI, insX]
  | cons q P ih =>
      have hq : q.1 ≠ p.1 := h q (by simp)
      have ih' := ih (fun r hr => h r (by simp [hr]))
      unfold insX
      split
      · have e2 : P.filter (fun r => r.1 != p.1) = P :=
          List.filter_eq_self.2 (fun r hr => by simpa using h r (by simp [hr]))
        simp [eraseI, List.filter_cons, hq, e2]
      · simpa [eraseI, List.filter_cons, hq] using ih'

theorem filterMap_erase (i : Nat) (v w : Pt) (P : List Punct) :
    (eraseI i P).filterMap (letterOf v w) = del i (P.filterMap (letterOf v w)) := by
  induction P with
  | nil => rfl
  | cons q P ih =>
      by_cases hq : q.1 = i
      · have e : eraseI i (q :: P) = eraseI i P := by simp [eraseI, hq]
        rw [e, ih]
        by_cases hc : crosses v w q.2 = true
        · simp [letterOf, hc, del, List.filter_cons, hq]
        · simp [letterOf, hc]
      · have e : eraseI i (q :: P) = q :: eraseI i P := by simp [eraseI, hq]
        rw [e, List.filterMap_cons, ih]
        by_cases hc : crosses v w q.2 = true
        · simp [letterOf, hc, del, List.filter_cons, hq]
        · simp [letterOf, hc]

theorem seq_erase (i : Nat) (P : List Punct) : ∀ γ, seq (eraseI i P) γ = del i (seq P γ)
  | v :: w :: rest => by
      simp only [seq, segWord, filterMap_erase, del, List.filter_append]
      rw [seq_erase i P (w :: rest)]
      split <;> simp [del, List.filter_reverse]
  | [] => rfl
  | [_] => rfl

def key (P : List Punct) (γ : List Pt) : List Letter := red (seq P γ)

/-- **PO2.** After adding `p` (fresh index), the old key is `red (del p new-key)`. -/
theorem refine_keys (p : Punct) (P : List Punct) (h : ∀ q ∈ P, q.1 ≠ p.1) (γ : List Pt) :
    key P γ = red (del p.1 (key (insX p P) γ)) := by
  unfold key
  rw [red_del_red, ← seq_erase, erase_insX p P h]

theorem refine_distinct (p : Punct) (P : List Punct) (h : ∀ q ∈ P, q.1 ≠ p.1) (γ γ' : List Pt)
    (hne : key P γ ≠ key P γ') : key (insX p P) γ ≠ key (insX p P) γ' := by
  intro e; apply hne; rw [refine_keys p P h γ, refine_keys p P h γ', e]

/-- **PO3 / H1 for `remove_puncture`.** -/
theorem coarsen_key (i : Nat) (P : List Punct) (γ : List Pt) :
    key (eraseI i P) γ = red (del i (key P γ)) := by
  unfold key; rw [red_del_red, seq_erase]

/-! ## Exponent sums (PO6) -/

def expsum (i : Nat) (l : List Letter) : Int :=
  (l.map (fun a => if a.1 = i then (if a.2 then (1 : Int) else -1) else 0)).sum

def invWord (l : List Letter) : List Letter := (l.map inv).reverse

theorem expsum_append (i : Nat) (l l' : List Letter) : expsum i (l ++ l') = expsum i l + expsum i l' := by
  simp [expsum, List.sum_append]

theorem expsum_pair (i : Nat) (x : Letter) : expsum i [x, inv x] = 0 := by
  obtain ⟨a, b⟩ := x; cases b <;> by_cases h : a = i <;> simp [expsum, inv, h]

theorem expsum_step {i : Nat} {l l' : List Letter} (h : Step l l') : expsum i l = expsum i l' := by
  obtain ⟨l1, l2, x, rfl, rfl⟩ := h
  have : l1 ++ x :: inv x :: l2 = l1 ++ [x, inv x] ++ l2 := by simp
  rw [this, expsum_append, expsum_append, expsum_pair, expsum_append]; omega

theorem expsum_red (i : Nat) (l : List Letter) : expsum i (red l) = expsum i l := by
  have h := star_red l
  suffices ∀ {a b}, Star a b → expsum i a = expsum i b from (this h).symm
  intro a b hab
  induction hab with
  | refl => rfl
  | step s _ ih => exact (expsum_step s).trans ih

theorem expsum_inv (i : Nat) (l : List Letter) : expsum i (invWord l) = - expsum i l := by
  induction l with
  | nil => simp [invWord, expsum]
  | cons x l ih =>
      have : invWord (x :: l) = invWord l ++ [inv x] := by simp [invWord]
      rw [this, expsum_append, ih]
      obtain ⟨a, b⟩ := x; cases b <;> by_cases h : a = i <;> simp [expsum, inv, h] <;> omega

/-- `relative_winding(γ, γ', p)`: the exponent sum of `g_p` in `w(γ)·w(γ')⁻¹`. -/
def relWind (P : List Punct) (γ γ' : List Pt) (i : Nat) : Int := expsum i (key P γ ++ invWord (key P γ'))

theorem relWind_eq (P : List Punct) (γ γ' : List Pt) (i : Nat) :
    relWind P γ γ' i = expsum i (seq P γ) - expsum i (seq P γ') := by
  simp only [relWind, expsum_append, expsum_inv, key, expsum_red]; omega

theorem rw_self (P : List Punct) (γ : List Pt) (i : Nat) : relWind P γ γ i = 0 := by
  rw [relWind_eq]; omega

theorem rw_antisymm (P : List Punct) (γ γ' : List Pt) (i : Nat) :
    relWind P γ γ' i = - relWind P γ' γ i := by
  rw [relWind_eq, relWind_eq]; omega

/-! ## Join values are order independent (PO4, value half; `L = (ℕ, max)`) -/

def joinV (vs : List Nat) : Nat := vs.foldl max 0

theorem join_perm {vs vs' : List Nat} (h : vs.Perm vs') : joinV vs = joinV vs' := by
  unfold joinV
  exact h.foldl_eq' (fun x _ y _ z => by simp only [Nat.max_assoc, Nat.max_comm x y]) 0

/-! ## The store -/

/-- `onSeg`: `p` lies on the closed segment `v w`. -/
def onSeg (v w p : Pt) : Bool :=
  decide ((w.1 - v.1) * (p.2 - v.2) = (w.2 - v.2) * (p.1 - v.1)) &&
    decide (min v.1 w.1 ≤ p.1 ∧ p.1 ≤ max v.1 w.1 ∧ min v.2 w.2 ≤ p.2 ∧ p.2 ≤ max v.2 w.2)

def onRay (p v : Pt) : Bool := decide (v.1 = p.1 ∧ p.2 ≤ v.2)

def segs : List Pt → List (Pt × Pt)
  | v :: w :: rest => (v, w) :: segs (w :: rest)
  | _ => []

structure Cfg where
  s : Pt
  t : Pt
deriving DecidableEq

/-- Generic: starts at `s`, ends at `t`, no segment meets a puncture, no vertex on a ray. -/
def generic (c : Cfg) (P : List Punct) (γ : List Pt) : Bool :=
  decide (γ.head? = some c.s) && decide (γ.getLast? = some c.t) &&
    (segs γ).all (fun e => P.all (fun q => !onSeg e.1 e.2 q.2)) &&
    γ.all (fun v => P.all (fun q => !onRay q.2 v))

structure St where
  P : List Punct
  nxt : Nat
  Φ : List (List Pt × Nat)
deriving DecidableEq

inductive Err | NotGeneric | Absent | Degenerate | NoPuncture | MergeConflict
deriving DecidableEq, Repr

def keyOf (S : St) (γ : List Pt) : List Letter := key S.P γ

def find? (S : St) (k : List Letter) : Option (List Pt × Nat) := S.Φ.find? (fun e => key S.P e.1 == k)

def putOp (c : Cfg) (S : St) (γ : List Pt) (val : Nat) : Except Err (St × List Letter × Bool) :=
  if !generic c S.P γ then .error .NotGeneric
  else
    let k := key S.P γ
    match find? S k with
    | some _ => .ok ({ S with Φ := S.Φ.map (fun e => if key S.P e.1 == k then (e.1, val) else e) }, k, false)
    | none => .ok ({ S with Φ := S.Φ ++ [(γ, val)] }, k, true)

def getOp (c : Cfg) (S : St) (γ : List Pt) : Except Err Nat :=
  if !generic c S.P γ then .error .NotGeneric
  else match find? S (key S.P γ) with
    | some e => .ok e.2
    | none => .error .Absent

def eraseOp (c : Cfg) (S : St) (γ : List Pt) : Except Err St :=
  if !generic c S.P γ then .error .NotGeneric
  else
    let k := key S.P γ
    match find? S k with
    | some _ => .ok { S with Φ := S.Φ.filter (fun e => key S.P e.1 != k) }
    | none => .error .Absent

def addP (c : Cfg) (S : St) (p : Pt) : Except Err St :=
  let reps := S.Φ.map Prod.fst
  if S.P.any (fun q => q.2 == p) || p == c.s || p == c.t || S.P.any (fun q => q.2.1 == p.1) ||
      reps.any (fun γ => (segs γ).any (fun e => onSeg e.1 e.2 p)) ||
      onRay p c.s || onRay p c.t || reps.any (fun γ => γ.any (fun v => onRay p v))
  then .error .Degenerate
  else .ok { S with P := insX (S.nxt, p) S.P, nxt := S.nxt + 1 }

/-- Letter rank for shortlex: `g_i < g_i⁻¹ < g_{i+1}`. -/
def rank (a : Letter) : Nat := 2 * a.1 + (if a.2 then 0 else 1)

def lexLt : List Letter → List Letter → Bool
  | [], _ :: _ => true
  | a :: l, b :: l' => rank a < rank b || (rank a == rank b && lexLt l l')
  | _, _ => false

def shortlexLt (l l' : List Letter) : Bool := l.length < l'.length || (l.length == l'.length && lexLt l l')

/-- `remove_puncture(i, mode)`; `join = false` is `Strict`. Each new class keeps the
representative of its member with the shortlex-least old key, and the `max` of the values. -/
def removeP (S : St) (i : Nat) (join : Bool) : Except Err St :=
  if !(S.P.any (fun q => q.1 == i)) then .error .NoPuncture
  else
    let P' := eraseI i S.P
    let nk := fun (e : List Pt × Nat) => key P' e.1
    let collide := S.Φ.any (fun e => S.Φ.any (fun f => e != f && nk e == nk f))
    if collide && !join then .error .MergeConflict
    else
      let keepRep := fun (e : List Pt × Nat) =>
        S.Φ.all (fun f => nk f != nk e || f == e || shortlexLt (key S.P e.1) (key S.P f.1))
      let Φ' := (S.Φ.filter keepRep).map (fun e =>
        (e.1, joinV ((S.Φ.filter (fun f => nk f == nk e)).map Prod.snd)))
      .ok { P := P', nxt := S.nxt, Φ := Φ' }

def homotopic (S : St) (γ γ' : List Pt) : Bool := key S.P γ == key S.P γ'

/-! ## I7's example run -/

def cfg : Cfg := ⟨(0, 0), (10, 0)⟩
def γb : List Pt := [(0, 0), (5, -1), (10, 0)]
def γc : List Pt := [(0, 0), (4, 1), (6, 1), (10, 0)]
def γd : List Pt := [(0, 0), (4, 1), (6, 1), (6, -1), (4, -1), (4, 1), (6, 1), (10, 0)]
def γf : List Pt := [(0, 0), (6, -1), (6, 1), (4, 1), (4, -1), (10, 0)]
def γe : List Pt := [(0, 0), (3, 5), (8, 5), (10, 0)]
def γs : List Pt := [(0, 0), (10, 0)]

def S0 : St := ⟨[(1, (5, 0))], 2, []⟩

def g (i : Nat) : Letter := (i, true)

def okSt : Except Err (St × List Letter × Bool) → St
  | .ok r => r.1
  | .error _ => S0

theorem ex_words : key S0.P γb = [] ∧ key S0.P γc = [g 1] ∧ key S0.P γd = [g 1, g 1] ∧
    key S0.P γf = [inv (g 1)] ∧ key S0.P γe = [g 1] := by decide +kernel

theorem ex_straight : putOp cfg S0 γs 0 = .error .NotGeneric := by decide +kernel

def S1 : St := okSt (putOp cfg (okSt (putOp cfg (okSt (putOp cfg (okSt (putOp cfg S0 γb 1)) γc 2)) γd 3)) γf 4)

theorem ex_four : S1.Φ.length = 4 ∧ getOp cfg S1 γe = .ok 2 ∧ homotopic S1 γc γe = true ∧
    relWind S1.P γd γb 1 = 2 := by decide +kernel

def S2 : St := match addP cfg S1 (7, 3) with | .ok S => S | .error _ => S1

theorem ex_add : (addP cfg S1 (7, 3)).toOption.isSome = true ∧
    S1.Φ.map (fun e => key S1.P e.1) = S2.Φ.map (fun e => key S2.P e.1) ∧
    key S2.P γe = [g 1, g 2] ∧ homotopic S2 γc γe = false ∧ getOp cfg S2 γe = .error .Absent := by decide +kernel

def S3 : St := okSt (putOp cfg S2 γe 7)

theorem ex_put_e : (match putOp cfg S2 γe 7 with | .ok r => some (r.2.1, r.2.2) | .error _ => none) =
    some ([g 1, g 2], true) ∧ S3.Φ.length = 5 := by decide +kernel

theorem ex_strict : removeP S3 1 false = .error .MergeConflict := by decide +kernel

def S4 : St := match removeP S3 1 true with | .ok S => S | .error _ => S3

theorem ex_join : S4.Φ.length = 2 ∧ getOp cfg S4 γc = .ok 4 ∧ getOp cfg S4 γe = .ok 7 ∧
    S4.Φ.map (fun e => (key S4.P e.1, e.2)) = [([], 4), ([g 2], 7)] ∧ (S4.Φ.head?.map Prod.fst) = some γb := by
  decide +kernel

/-- Degenerate puncture additions: on a representative's segment, and with a vertex on the new
ray (I7 `Fail:Degenerate`); and `NoPuncture`. -/
theorem ex_degenerate : addP cfg S1 (5, 1) = .error .Degenerate ∧ addP cfg S1 (4, -5) = .error .Degenerate ∧
    removeP S1 9 true = .error .NoPuncture := by decide +kernel

end Quintessence.Validation.V3.I7

#print axioms Quintessence.Validation.V3.I7.red_del_red
#print axioms Quintessence.Validation.V3.I7.refine_distinct
#print axioms Quintessence.Validation.V3.I7.coarsen_key
#print axioms Quintessence.Validation.V3.I7.rw_antisymm
#print axioms Quintessence.Validation.V3.I7.ex_join
