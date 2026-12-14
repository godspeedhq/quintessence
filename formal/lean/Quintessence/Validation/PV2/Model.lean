/-!
# Stage D round 2, blind invention B2-2 (escrowed multi-value branching): the invention's invariants

Status: **Machine-checked for every reachable state** of the invention's abstract repository, for
every key list and every budget `B`; plus the invention's small model (closed computations).
No imports beyond Lean core. No `sorry`, `admit`, `axiom` or `native_decide`.
Result file: `validation/results/round2/PB2-2.md`.

This file checks the *subject*, not the foundation. It mechanises the points the invention's author
left open:
* **(C1) conservation** `Σ_{h ∈ Heads} H_h + U = B` (`reach_inv`, field `cons`), including the
  merge truncation bound `ρ_v ≤ Avail` (`rho_merge_le`) and `delete` with `write`'s release rule;
* **(C2)** `r_v ≥ 0` as natural numbers, i.e. every subtraction is guarded (`consume`, `fork`) or
  bounded (`merge`: `rho_merge_le`);
* **(C4) heads pairwise incomparable** under ancestry (field `incomp`), flagged "not mechanised";
* every version is an ancestor of some head (field `allAnc`), so the invention's
  `U = Σ_{v ∈ anc*(Heads)} n_v` equals `Σ_v n_v` over all versions, the form used in `cons`.

Model: versions are indices into `vs`, in creation order; the "fixed total order on version
identifiers" is this creation order (`maxE`). Keys are a duplicate-free list `ks`, **greatest first**
under `<_K`, so "the `|Cf| − Avail` keys of `Cf` that are greatest" is `Cf.take (|Cf| − Avail)`.
Values and keys are naturals. An operation fails (`none`) exactly as the invention says.
-/

namespace Quintessence.Validation.PV2

structure Ver where
  par : List Nat
  M : Nat → List (Nat × Nat)   -- key ↦ entries `(x, dot)`
  r : Nat
  n : Nat

structure St where
  vs : List Ver
  heads : List Nat

def dflt : Ver := ⟨[], fun _ => [], 0, 0⟩
def ver (vs : List Ver) (i : Nat) : Ver := vs.getD i dflt

def confl (M : Nat → List (Nat × Nat)) (k : Nat) : Bool := decide (2 ≤ (M k).length)

section Defs
variable (ks : List Nat)

/-- `ρ`: the number of conflicted keys. -/
def rho (M : Nat → List (Nat × Nat)) : Nat := ks.countP (confl M)

/-- `H_v = r_v + ρ_v`. -/
def H (vs : List Ver) (h : Nat) : Nat := (ver vs h).r + rho ks (ver vs h).M

/-- `u ∈ anc*(w)`, decided by bounded search (parents have smaller indices). -/
def ancB (vs : List Ver) : Nat → Nat → Nat → Bool
  | 0, u, w => u == w
  | f + 1, u, w => u == w || (ver vs w).par.any (fun p => ancB vs f u p)

def isAnc (vs : List Ver) (u w : Nat) : Bool := ancB vs (w + 1) u w

/-- Raw merge: an entry survives unless the other side has seen its dot and dropped it. -/
def mstar (vs : List Ver) (h g k : Nat) : List (Nat × Nat) :=
  let Mh := (ver vs h).M k
  let Mg := (ver vs g).M k
  Mh.filter (fun e => !isAnc vs e.2 g || decide (e ∈ Mg)) ++
  Mg.filter (fun e => decide (e ∉ Mh) && !isAnc vs e.2 h)

/-- The entry with the largest dot (creation order). -/
def maxE (l : List (Nat × Nat)) : Nat × Nat :=
  l.foldl (fun a e => if a.2 < e.2 then e else a) (l.headD (0, 0))

/-- A truncated key: `M_pref(k)` restricted to `M*(k)` if that is a single entry, else the entry of
`M*(k)` with the largest dot. Always exactly one entry. -/
def trunc (vs : List Ver) (h g pref k : Nat) : List (Nat × Nat) :=
  let R := ((ver vs pref).M k).filter (fun e => decide (e ∈ mstar vs h g k))
  if R.length = 1 then R else [maxE (mstar vs h g k)]

def avail (vs : List Ver) (h g : Nat) : Nat := H ks vs h + H ks vs g
def cfl (vs : List Ver) (h g : Nat) : List Nat := ks.filter (confl (mstar vs h g))
def tset (vs : List Ver) (h g : Nat) : List Nat :=
  (cfl ks vs h g).take ((cfl ks vs h g).length - avail ks vs h g)

def mergeM (vs : List Ver) (h g pref : Nat) (k : Nat) : List (Nat × Nat) :=
  if k ∈ tset ks vs h g then trunc vs h g pref k else mstar vs h g k

inductive Op where
  | write (h k x : Nat)
  | del (h k : Nat)
  | consume (h q : Nat)
  | fork (h q : Nat)
  | merge (h g pref : Nat)

/-- One operation. `none` = fails, state unchanged. -/
def exec (st : St) : Op → Option St
  | .write h k x =>
    if h ∈ st.heads ∧ k ∈ ks then
      let V := ver st.vs h
      some ⟨st.vs ++ [⟨[h], fun k' => if k' = k then [(x, st.vs.length)] else V.M k',
        V.r + (if confl V.M k then 1 else 0), 0⟩], st.vs.length :: st.heads.erase h⟩
    else none
  | .del h k =>
    if h ∈ st.heads ∧ k ∈ ks then
      let V := ver st.vs h
      some ⟨st.vs ++ [⟨[h], fun k' => if k' = k then [] else V.M k',
        V.r + (if confl V.M k then 1 else 0), 0⟩], st.vs.length :: st.heads.erase h⟩
    else none
  | .consume h q =>
    if h ∈ st.heads ∧ q ≤ (ver st.vs h).r then
      let V := ver st.vs h
      some ⟨st.vs ++ [⟨[h], V.M, V.r - q, q⟩], st.vs.length :: st.heads.erase h⟩
    else none
  | .fork h q =>
    if h ∈ st.heads ∧ rho ks (ver st.vs h).M = 0 ∧ q ≤ (ver st.vs h).r then
      let V := ver st.vs h
      some ⟨st.vs ++ [⟨[h], V.M, V.r - q, 0⟩, ⟨[h], V.M, q, 0⟩],
        st.vs.length :: (st.vs.length + 1) :: st.heads.erase h⟩
    else none
  | .merge h g pref =>
    if h ∈ st.heads ∧ g ∈ st.heads ∧ h ≠ g ∧ (pref = h ∨ pref = g) then
      let Mv := mergeM ks st.vs h g pref
      some ⟨st.vs ++ [⟨[h, g], Mv, avail ks st.vs h g - rho ks Mv, 0⟩],
        st.vs.length :: (st.heads.erase h).erase g⟩
    else none

/-- Genesis: `g0` with empty map and the whole budget. -/
def init (B : Nat) : St := ⟨[⟨[], fun _ => [], B, 0⟩], [0]⟩

inductive Reach (B : Nat) : St → Prop
  | init : Reach B (init B)
  | step {st st' : St} (op : Op) : Reach B st → exec ks st op = some st' → Reach B st'

end Defs

/-! ## Ancestry -/

inductive Anc (vs : List Ver) : Nat → Nat → Prop
  | refl (u : Nat) : Anc vs u u
  | step {u p w : Nat} : p ∈ (ver vs w).par → Anc vs u p → Anc vs u w

theorem ver_lt {vs ws : List Ver} {i : Nat} (h : i < vs.length) : ver (vs ++ ws) i = ver vs i := by
  unfold ver; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem ver_ge {vs : List Ver} {i : Nat} (h : vs.length ≤ i) : ver vs i = dflt := by
  unfold ver; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem ver_len (vs : List Ver) (x : Ver) (ws : List Ver) : ver (vs ++ x :: ws) vs.length = x := by
  unfold ver; simp [List.getD_eq_getElem?_getD]

theorem ver_len1 (vs : List Ver) (x y : Ver) : ver (vs ++ [x, y]) (vs.length + 1) = y := by
  unfold ver; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- Ancestry among old versions is unchanged by appending versions. -/
theorem anc_grow {vs : List Ver} (ws : List Ver) {u w : Nat} (h : Anc vs u w) : Anc (vs ++ ws) u w := by
  induction h with
  | refl => exact Anc.refl _
  | @step p w hp _ ih =>
    by_cases hw : w < vs.length
    · exact Anc.step (by rw [ver_lt hw]; exact hp) ih
    · rw [ver_ge (Nat.le_of_not_lt hw)] at hp; simp [dflt] at hp

def ParLt (vs : List Ver) : Prop := ∀ i, i < vs.length → ∀ p ∈ (ver vs i).par, p < i

theorem anc_le {vs : List Ver} (hP : ParLt vs) {u w : Nat} (h : Anc vs u w) : u ≤ w := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step p w hp _ ih =>
    by_cases hw : w < vs.length
    · exact Nat.le_trans ih (Nat.le_of_lt (hP w hw p hp))
    · rw [ver_ge (Nat.le_of_not_lt hw)] at hp; simp [dflt] at hp

theorem anc_shrink {vs ws : List Ver} (hP : ParLt vs) {u w : Nat} (h : Anc (vs ++ ws) u w)
    (hw : w < vs.length) : Anc vs u w := by
  induction h with
  | refl => exact Anc.refl _
  | @step p w hp _ ih =>
    rw [ver_lt hw] at hp
    exact Anc.step hp (ih (Nat.lt_trans (hP w hw p hp) hw))

theorem anc_trans {vs : List Ver} {u p w : Nat} (h1 : Anc vs u p) (h2 : Anc vs p w) : Anc vs u w := by
  induction h2 with
  | refl => exact h1
  | step hp _ ih => exact Anc.step hp ih

/-- An ancestor of a freshly appended version `x` (index `vs.length`) is `x` itself or an ancestor
of one of its (old) parents. -/
theorem anc_new {vs ws : List Ver} {x : Ver} (hP : ParLt vs) (hx : ∀ p ∈ x.par, p < vs.length)
    {u : Nat} (h : Anc (vs ++ x :: ws) u vs.length) :
    u = vs.length ∨ ∃ p ∈ x.par, Anc vs u p := by
  cases h with
  | refl => exact Or.inl rfl
  | step hp ha =>
    rw [ver_len] at hp
    exact Or.inr ⟨_, hp, anc_shrink hP ha (hx _ hp)⟩

/-! ## Counting lemmas -/

theorem countP_ext {l : List Nat} {p q : Nat → Bool} (h : ∀ j ∈ l, q j = p j) :
    l.countP q = l.countP p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons]
    rw [h a List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

theorem countP_set {l : List Nat} (hl : l.Nodup) {k : Nat} (hk : k ∈ l) {p q : Nat → Bool}
    (hpq : ∀ j, j ≠ k → q j = p j) (hq : q k = false) :
    l.countP q + (if p k then 1 else 0) = l.countP p := by
  induction l with
  | nil => simp at hk
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    by_cases hak : a = k
    · subst hak
      have hrest : l.countP q = l.countP p := by
        apply countP_ext
        intro j hj; exact hpq j (fun e => hl.1 (e ▸ hj))
      simp only [List.countP_cons, hq, hrest]
      cases p a <;> simp
    · have hk' : k ∈ l := by
        rcases List.mem_cons.mp hk with h | h
        · exact absurd h.symm hak
        · exact h
      have := ih hl.2 hk'
      simp only [List.countP_cons, hpq a hak]
      omega

theorem sum_erase {l : List Nat} {h : Nat} (hm : h ∈ l) (f : Nat → Nat) :
    ((l.erase h).map f).sum + f h = (l.map f).sum := by
  induction l with
  | nil => simp at hm
  | cons a l ih =>
    by_cases hah : a = h
    · subst hah; simp [List.erase_cons_head]; omega
    · have hm' : h ∈ l := by
        rcases List.mem_cons.mp hm with e | e
        · exact absurd e.symm hah
        · exact e
      rw [List.erase_cons_tail (by simpa using hah)]
      simp only [List.map_cons, List.sum_cons]
      have := ih hm'; omega

theorem filter_not_take {l : List Nat} (hl : l.Nodup) (e : Nat) :
    l.filter (fun k => decide (k ∉ l.take e)) = l.drop e := by
  induction l generalizing e with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    cases e with
    | zero => simp
    | succ e =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.filter_cons, List.mem_cons, true_or,
        not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [← ih hl.2 e]
      apply List.filter_congr
      intro j hj
      have : j ≠ a := fun h => hl.1 (h ▸ hj)
      simp [this]

/-! ## Merge: the truncation bound `ρ_v ≤ Avail` -/

theorem trunc_len (vs : List Ver) (h g pref k : Nat) : (trunc vs h g pref k).length = 1 := by
  simp only [trunc]; split <;> simp_all

theorem rho_merge (ks : List Nat) (hks : ks.Nodup) (vs : List Ver) (h g pref : Nat) :
    rho ks (mergeM ks vs h g pref) = (cfl ks vs h g).length - ((cfl ks vs h g).length - avail ks vs h g) := by
  have hc : ∀ k, confl (mergeM ks vs h g pref) k =
      (decide (k ∉ tset ks vs h g) && confl (mstar vs h g) k) := by
    intro k
    by_cases hk : k ∈ tset ks vs h g
    · have e : mergeM ks vs h g pref k = trunc vs h g pref k := by simp [mergeM, hk]
      simp only [confl, e, trunc_len, hk]; simp
    · have e : mergeM ks vs h g pref k = mstar vs h g k := by simp [mergeM, hk]
      simp only [confl, e, hk]; simp
  unfold rho
  rw [countP_ext (fun k _ => hc k)]
  have hnd : (cfl ks vs h g).Nodup := hks.filter _
  have h2 : ks.countP (fun k => decide (k ∉ tset ks vs h g) && confl (mstar vs h g) k) =
      ((cfl ks vs h g).filter (fun k => decide (k ∉ tset ks vs h g))).length := by
    unfold cfl
    rw [List.countP_eq_length_filter, List.filter_filter]
  rw [h2]
  unfold tset
  rw [filter_not_take hnd, List.length_drop]

theorem rho_merge_le (ks : List Nat) (hks : ks.Nodup) (vs : List Ver) (h g pref : Nat) :
    rho ks (mergeM ks vs h g pref) ≤ avail ks vs h g := by
  rw [rho_merge ks hks]; omega

/-! ## The invariant -/

structure Inv (ks : List Nat) (B : Nat) (st : St) : Prop where
  wf : ∀ h ∈ st.heads, h < st.vs.length
  parlt : ParLt st.vs
  nodup : st.heads.Nodup
  incomp : ∀ a ∈ st.heads, ∀ b ∈ st.heads, a ≠ b → ¬ Anc st.vs a b
  allAnc : ∀ u, u < st.vs.length → ∃ h ∈ st.heads, Anc st.vs u h
  cons : (st.heads.map (H ks st.vs)).sum + (st.vs.map (·.n)).sum = B

theorem inv_init (ks : List Nat) (B : Nat) : Inv ks B (init B) where
  wf := by simp [init]
  parlt := by intro i hi p hp; simp [init] at hi; subst hi; simp [ver, init] at hp
  nodup := by simp [init]
  incomp := by intro a ha b hb hab; simp [init] at ha hb; omega
  allAnc := by intro u hu; simp [init] at hu; subst hu; exact ⟨0, by simp [init], Anc.refl 0⟩
  cons := by
    simp [init, H, ver, rho, confl]

theorem sum_heads_grow {ks : List Nat} {vs ws : List Ver} {l : List Nat}
    (h : ∀ x ∈ l, x < vs.length) : (l.map (H ks (vs ++ ws))).sum = (l.map (H ks vs)).sum := by
  congr 1
  apply List.map_congr_left
  intro x hx
  unfold H; rw [ver_lt (h x hx)]

theorem mem_erase_of {l : List Nat} {a b : Nat} (h : a ∈ l.erase b) : a ∈ l := List.mem_of_mem_erase h

theorem parlt_one {vs : List Ver} (hP : ParLt vs) {x : Ver} (hx : ∀ p ∈ x.par, p < vs.length) :
    ParLt (vs ++ [x]) := by
  intro i hi p hp
  by_cases hil : i < vs.length
  · rw [ver_lt hil] at hp; exact hP i hil p hp
  · have : i = vs.length := by simp at hi; omega
    subst this
    rw [ver_len] at hp; exact hx p hp

/-- The new head of a one-version step (`write`, `delete`, `consume`). -/
theorem inv_single {ks : List Nat} {B : Nat} {st : St} (hI : Inv ks B st) {h : Nat} (hh : h ∈ st.heads)
    (x : Ver) (hpar : x.par = [h]) (hH : x.r + rho ks x.M + x.n = H ks st.vs h) :
    Inv ks B ⟨st.vs ++ [x], st.vs.length :: st.heads.erase h⟩ := by
  have hhl := hI.wf h hh
  have hx : ∀ p ∈ x.par, p < st.vs.length := by rw [hpar]; simp [hhl]
  have hP := parlt_one hI.parlt hx
  refine ⟨?_, hP, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_cons] at ha
    simp only [List.length_append, List.length_singleton]
    rcases ha with rfl | ha
    · omega
    · have := hI.wf a (mem_erase_of ha); omega
  · refine List.nodup_cons.mpr ⟨fun hm => ?_, hI.nodup.erase h⟩
    have := hI.wf _ (mem_erase_of hm); omega
  · intro a ha b hb hab hanc
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact hab rfl
    · -- the new version is an ancestor of an old head: impossible
      have := anc_le hP hanc
      have := hI.wf b (mem_erase_of hb); omega
    · -- an old head `a` (≠ h) is an ancestor of the new version: then of `h`
      have hal := hI.wf a (mem_erase_of ha)
      rcases anc_new (ws := []) hI.parlt hx hanc with e | ⟨p, hp, hap⟩
      · omega
      · rw [hpar] at hp; simp at hp; subst hp
        have hah : a ≠ p := fun e => by
          subst e; exact (List.Nodup.not_mem_erase hI.nodup) ha
        exact hI.incomp a (mem_erase_of ha) p hh hah hap
    · exact hI.incomp a (mem_erase_of ha) b (mem_erase_of hb) hab
        (anc_shrink hI.parlt hanc (hI.wf b (mem_erase_of hb)))
  · intro u hu
    by_cases hul : u < st.vs.length
    · obtain ⟨h', hh', ha⟩ := hI.allAnc u hul
      by_cases he : h' = h
      · subst he
        refine ⟨st.vs.length, List.mem_cons_self, Anc.step (p := h') ?_ (anc_grow _ ha)⟩
        rw [ver_len, hpar]; simp
      · exact ⟨h', List.mem_cons_of_mem _ ((List.mem_erase_of_ne he).mpr hh'), anc_grow _ ha⟩
    · have : u = st.vs.length := by simp at hu; omega
      subst this
      exact ⟨st.vs.length, List.mem_cons_self, Anc.refl _⟩
  · have hs := sum_erase hh (H ks st.vs)
    have hg := sum_heads_grow (ks := ks) (ws := [x]) (l := st.heads.erase h) (fun a ha => hI.wf a (mem_erase_of ha))
    have hv : H ks (st.vs ++ [x]) st.vs.length = x.r + rho ks x.M := by unfold H; rw [ver_len]
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
      List.sum_singleton, hg, hv, List.map_nil, List.sum_nil]
    have := hI.cons
    omega

theorem rho_write (ks : List Nat) (hks : ks.Nodup) {k : Nat} (hk : k ∈ ks) (M : Nat → List (Nat × Nat))
    (l : List (Nat × Nat)) (hl : l.length ≤ 1) :
    rho ks (fun k' => if k' = k then l else M k') + (if confl M k then 1 else 0) = rho ks M := by
  unfold rho
  apply countP_set hks hk
  · intro j hj; simp [confl, hj]
  · simp [confl]; omega

theorem inv_fork {ks : List Nat} {B : Nat} {st : St} (hI : Inv ks B st) {h : Nat} (hh : h ∈ st.heads)
    (x1 x2 : Ver) (hp1 : x1.par = [h]) (hp2 : x2.par = [h])
    (hH : (x1.r + rho ks x1.M) + (x2.r + rho ks x2.M) + (x1.n + x2.n) = H ks st.vs h) :
    Inv ks B ⟨st.vs ++ [x1, x2], st.vs.length :: (st.vs.length + 1) :: st.heads.erase h⟩ := by
  have hhl := hI.wf h hh
  have e2 : st.vs ++ [x1, x2] = (st.vs ++ [x1]) ++ [x2] := by simp
  have hP1 : ParLt (st.vs ++ [x1]) := parlt_one hI.parlt (by rw [hp1]; simp [hhl])
  have hP : ParLt (st.vs ++ [x1, x2]) := by
    rw [e2]; exact parlt_one hP1 (by rw [hp2]; simp; omega)
  have v1 : ver (st.vs ++ [x1, x2]) st.vs.length = x1 := ver_len _ _ _
  have v2 : ver (st.vs ++ [x1, x2]) (st.vs.length + 1) = x2 := ver_len1 _ _ _
  have anc12 : ∀ u w, (w = st.vs.length ∨ w = st.vs.length + 1) →
      Anc (st.vs ++ [x1, x2]) u w → u = w ∨ Anc st.vs u h := by
    intro u w hw ha
    cases ha with
    | refl => exact Or.inl rfl
    | step hp ha' =>
      rcases hw with rfl | rfl
      · rw [v1, hp1] at hp; simp at hp; subst hp
        exact Or.inr (anc_shrink hI.parlt ha' hhl)
      · rw [v2, hp2] at hp; simp at hp; subst hp
        exact Or.inr (anc_shrink hI.parlt ha' hhl)
  refine ⟨?_, hP, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_cons] at ha
    simp only [List.length_append]
    rcases ha with rfl | rfl | ha
    · simp
    · simp
    · have := hI.wf a (mem_erase_of ha); simp; omega
  · simp only [List.nodup_cons, List.mem_cons]
    refine ⟨?_, ?_, hI.nodup.erase h⟩
    · intro hm; rcases hm with e | hm
      · omega
      · have := hI.wf _ (mem_erase_of hm); omega
    · intro hm; have := hI.wf _ (mem_erase_of hm); omega
  · intro a ha b hb hab hanc
    simp only [List.mem_cons] at ha hb
    have newb : ∀ b, (b = st.vs.length ∨ b = st.vs.length + 1) → ∀ a, a ≠ b →
        (a = st.vs.length ∨ a = st.vs.length + 1 ∨ a ∈ st.heads.erase h) →
        Anc (st.vs ++ [x1, x2]) a b → False := by
      intro b hb a hab ha hanc
      rcases anc12 a b hb hanc with e | hah
      · exact hab e
      · rcases ha with rfl | rfl | ha
        · have := anc_le hI.parlt hah; omega
        · have := anc_le hI.parlt hah; omega
        · have hne : a ≠ h := fun e => by subst e; exact (List.Nodup.not_mem_erase hI.nodup) ha
          exact hI.incomp a (mem_erase_of ha) h hh hne hah
    rcases hb with rfl | rfl | hb
    · exact newb _ (Or.inl rfl) a hab ha hanc
    · exact newb _ (Or.inr rfl) a hab ha hanc
    · have hbl := hI.wf b (mem_erase_of hb)
      have hold := anc_shrink (ws := [x1, x2]) hI.parlt hanc hbl
      rcases ha with rfl | rfl | ha
      · have := anc_le hI.parlt hold; omega
      · have := anc_le hI.parlt hold; omega
      · exact hI.incomp a (mem_erase_of ha) b (mem_erase_of hb) hab hold
  · intro u hu
    by_cases hul : u < st.vs.length
    · obtain ⟨h', hh', ha⟩ := hI.allAnc u hul
      by_cases he : h' = h
      · subst he
        refine ⟨st.vs.length, List.mem_cons_self, Anc.step (p := h') ?_ (anc_grow _ ha)⟩
        rw [v1, hp1]; simp
      · exact ⟨h', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((List.mem_erase_of_ne he).mpr hh')),
          anc_grow _ ha⟩
    · simp at hu
      by_cases h1 : u = st.vs.length
      · subst h1; exact ⟨_, List.mem_cons_self, Anc.refl _⟩
      · have : u = st.vs.length + 1 := by omega
        subst this
        exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Anc.refl _⟩
  · have hs := sum_erase hh (H ks st.vs)
    have hg := sum_heads_grow (ks := ks) (ws := [x1, x2]) (l := st.heads.erase h) (fun a ha => hI.wf a (mem_erase_of ha))
    have hv1 : H ks (st.vs ++ [x1, x2]) st.vs.length = x1.r + rho ks x1.M := by unfold H; rw [v1]
    have hv2 : H ks (st.vs ++ [x1, x2]) (st.vs.length + 1) = x2.r + rho ks x2.M := by unfold H; rw [v2]
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, hg, hv1, hv2,
      List.map_nil, List.sum_nil]
    have := hI.cons
    omega

theorem inv_merge {ks : List Nat} {B : Nat} {st : St} (hI : Inv ks B st) {h g : Nat}
    (hh : h ∈ st.heads) (hg : g ∈ st.heads) (hne : h ≠ g) (x : Ver) (hpx : x.par = [h, g])
    (hH : x.r + rho ks x.M + x.n = H ks st.vs h + H ks st.vs g) :
    Inv ks B ⟨st.vs ++ [x], st.vs.length :: (st.heads.erase h).erase g⟩ := by
  have hhl := hI.wf h hh
  have hgl := hI.wf g hg
  have hx : ∀ p ∈ x.par, p < st.vs.length := by
    intro p hp; rw [hpx] at hp; simp at hp; rcases hp with rfl | rfl <;> assumption
  have hP := parlt_one hI.parlt hx
  have hge : g ∈ st.heads.erase h := (List.mem_erase_of_ne (Ne.symm hne)).mpr hg
  have rest : ∀ a, a ∈ (st.heads.erase h).erase g → a ∈ st.heads ∧ a ≠ h ∧ a ≠ g := by
    intro a ha
    have ha1 := mem_erase_of ha
    refine ⟨mem_erase_of ha1, ?_, ?_⟩
    · intro e; subst e; exact (List.Nodup.not_mem_erase hI.nodup) ha1
    · intro e; subst e; exact (List.Nodup.not_mem_erase (hI.nodup.erase h)) ha
  refine ⟨?_, hP, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_cons] at ha
    simp only [List.length_append, List.length_singleton]
    rcases ha with rfl | ha
    · omega
    · have := hI.wf a (rest a ha).1; omega
  · refine List.nodup_cons.mpr ⟨fun hm => ?_, (hI.nodup.erase h).erase g⟩
    have := hI.wf _ (rest _ hm).1; omega
  · intro a ha b hb hab hanc
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact hab rfl
    · have := anc_le hP hanc
      have := hI.wf b (rest b hb).1; omega
    · obtain ⟨ha1, hah, hag⟩ := rest a ha
      have hal := hI.wf a ha1
      rcases anc_new (ws := []) hI.parlt hx hanc with e | ⟨p, hp, hap⟩
      · omega
      · rw [hpx] at hp; simp at hp
        rcases hp with rfl | rfl
        · exact hI.incomp a ha1 _ hh hah hap
        · exact hI.incomp a ha1 _ hg hag hap
    · obtain ⟨ha1, _, _⟩ := rest a ha
      obtain ⟨hb1, _, _⟩ := rest b hb
      exact hI.incomp a ha1 b hb1 hab (anc_shrink hI.parlt hanc (hI.wf b hb1))
  · intro u hu
    by_cases hul : u < st.vs.length
    · obtain ⟨h', hh', ha⟩ := hI.allAnc u hul
      by_cases e1 : h' = h
      · subst e1
        exact ⟨st.vs.length, List.mem_cons_self,
          Anc.step (p := h') (by rw [ver_len, hpx]; simp) (anc_grow _ ha)⟩
      · by_cases e2 : h' = g
        · subst e2
          exact ⟨st.vs.length, List.mem_cons_self,
            Anc.step (p := h') (by rw [ver_len, hpx]; simp) (anc_grow _ ha)⟩
        · refine ⟨h', List.mem_cons_of_mem _ ?_, anc_grow _ ha⟩
          exact (List.mem_erase_of_ne e2).mpr ((List.mem_erase_of_ne e1).mpr hh')
    · have : u = st.vs.length := by simp at hu; omega
      subst this
      exact ⟨st.vs.length, List.mem_cons_self, Anc.refl _⟩
  · have hs1 := sum_erase hh (H ks st.vs)
    have hs2 := sum_erase hge (H ks st.vs)
    have hgr := sum_heads_grow (ks := ks) (ws := [x]) (fun a ha => hI.wf a (rest a ha).1)
    have hv : H ks (st.vs ++ [x]) st.vs.length = x.r + rho ks x.M := by unfold H; rw [ver_len]
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, hgr, hv, List.map_nil, List.sum_nil]
    have := hI.cons
    omega

theorem step_inv {ks : List Nat} (hks : ks.Nodup) {B : Nat} {st st' : St} (hI : Inv ks B st)
    (op : Op) (he : exec ks st op = some st') : Inv ks B st' := by
  cases op with
  | write h k x =>
    by_cases hc : h ∈ st.heads ∧ k ∈ ks
    · simp only [exec, if_pos hc, Option.some.injEq] at he
      subst he
      apply inv_single hI hc.1 _ rfl
      have := rho_write ks hks hc.2 (ver st.vs h).M [(x, st.vs.length)] (by simp)
      unfold H; simp only; omega
    · simp [exec, hc] at he
  | del h k =>
    by_cases hc : h ∈ st.heads ∧ k ∈ ks
    · simp only [exec, if_pos hc, Option.some.injEq] at he
      subst he
      apply inv_single hI hc.1 _ rfl
      have := rho_write ks hks hc.2 (ver st.vs h).M [] (by simp)
      unfold H; simp only; omega
    · simp [exec, hc] at he
  | consume h q =>
    by_cases hc : h ∈ st.heads ∧ q ≤ (ver st.vs h).r
    · simp only [exec, if_pos hc, Option.some.injEq] at he
      subst he
      apply inv_single hI hc.1 _ rfl
      have := hc.2
      unfold H; simp only; omega
    · simp [exec, hc] at he
  | fork h q =>
    by_cases hc : h ∈ st.heads ∧ rho ks (ver st.vs h).M = 0 ∧ q ≤ (ver st.vs h).r
    · simp only [exec, if_pos hc, Option.some.injEq] at he
      subst he
      obtain ⟨hh, hrho, hq⟩ := hc
      apply inv_fork hI hh _ _ rfl rfl
      unfold H; simp only; omega
    · simp [exec, hc] at he
  | merge h g pref =>
    by_cases hc : h ∈ st.heads ∧ g ∈ st.heads ∧ h ≠ g ∧ (pref = h ∨ pref = g)
    · simp only [exec, if_pos hc, Option.some.injEq] at he
      subst he
      obtain ⟨hh, hg, hne, _⟩ := hc
      apply inv_merge hI hh hg hne _ rfl
      have := rho_merge_le ks hks st.vs h g pref
      have hav : avail ks st.vs h g = H ks st.vs h + H ks st.vs g := rfl
      simp only; omega
    · simp [exec, hc] at he

/-- **(C1), (C2), (C4)**, and ancestor-closure, for every reachable repository state. -/
theorem reach_inv {ks : List Nat} (hks : ks.Nodup) {B : Nat} {st : St} (h : Reach ks B st) :
    Inv ks B st := by
  induction h with
  | init => exact inv_init ks B
  | step op _ he ih => exact step_inv hks ih op he

/-! ## The invention's small model: `B = 2`, `K = {k1 < k2}` -/

/-- Keys greatest first: `k2 = 2`, `k1 = 1`. -/
def ks2 : List Nat := [2, 1]

def run (st : St) : List Op → St
  | [] => st
  | op :: ops => match exec ks2 st op with
    | some st' => run st' ops
    | none => st

/-- Value `x` of each entry at key `k` of version `v`, and the conflict flag. -/
def readV (st : St) (v k : Nat) : List Nat := ((ver st.vs v).M k).map (·.1)
def U (st : St) : Nat := (st.vs.map (·.n)).sum

/-- `fork(g0, 0)` → `a = 1` (r = 2), `b = 2` (r = 0); in `a`: `k1 := 1` (3), `k2 := 1` (4);
in `b`: `k1 := 2` (5), `k2 := 2` (6); `merge(4, 6, pref = 4)` (7). -/
def ops1 : List Op :=
  [.fork 0 0, .write 1 1 1, .write 3 2 1, .write 2 1 2, .write 5 2 2, .merge 4 6 4]

theorem small_both_surface :
    let st := run (init 2) ops1
    readV st 7 1 = [1, 2] ∧ readV st 7 2 = [1, 2] ∧ (ver st.vs 7).r = 0 ∧ rho ks2 (ver st.vs 7).M = 2 ∧
    st.heads = [7] ∧ U st = 0 := by decide

/-- Variant: `a` first does `consume(1)` (3). Then `Avail = 1`, only `k1` surfaces, `k2` resolves to
`a`'s value 1, `r = 0`, `ρ = 1`, `U = 1`; a later `write(v, k1, 7)` gives `r = 1`, `ρ = 0`. -/
def ops2 : List Op :=
  [.fork 0 0, .consume 1 1, .write 3 1 1, .write 4 2 1, .write 2 1 2, .write 6 2 2, .merge 5 7 5]

theorem small_truncated :
    let st := run (init 2) ops2
    readV st 8 1 = [1, 2] ∧ readV st 8 2 = [1] ∧ (ver st.vs 8).r = 0 ∧ rho ks2 (ver st.vs 8).M = 1 ∧
    U st = 1 ∧
    (let st' := run st [.write 8 1 7]
     readV st' 9 1 = [7] ∧ (ver st'.vs 9).r = 1 ∧ rho ks2 (ver st'.vs 9).M = 0) := by decide

/-- A conflicted branch cannot fork, a stale head fails, and `merge(h, h)` fails. -/
theorem small_failures :
    let st := run (init 2) ops1
    (exec ks2 st (.fork 7 0)).isNone = true ∧ (exec ks2 st (.write 4 1 9)).isNone = true ∧
    (exec ks2 st (.merge 7 7 7)).isNone = true := by decide

/-- Truncation is budget-path dependent: with `pref = b` instead, `k2` resolves to `b`'s value. -/
theorem small_pref :
    readV (run (init 2) (ops2.dropLast ++ [.merge 5 7 7])) 8 2 = [2] := by decide

#print axioms reach_inv
#print axioms rho_merge_le
#print axioms small_both_surface
#print axioms small_truncated

end Quintessence.Validation.PV2
