import Quintessence.C45.Model
import Quintessence.C45Cost.Defs
import Quintessence.C43.Phase2.Specs
import Quintessence.C44.Accommodation2.TBDefs
import Quintessence.C44.Accommodation2.GRSpec
import Quintessence.C44.Accommodation2.ThGCl

/-!
# C-4.7 faithfulness lemmas, FS-11, FS-13, FS-14, §3 (F-018)

Status: **Machine-checked.** One lemma (or vector) per part-A row of
`foundations/candidates/C-4.7.md` §4.0 that carries `MATCH-PENDING-LEMMA` and names a
check on templates, decoders, specifications or the accommodation relation (rows
C-11.*, C-13-SIG, C-14-*, S-KV, S-TB, S-GR, S-CL). The accommodation relation is
Model-C4.5's `AccR` (C45 `Model.lean`), which uses C4.3′'s `A0`, `A1`, `A3`, `A4`, `T1`,
`T2` and C45's `KReachR`, `A2R`, `A5R`.

**False rows.**
* C-11.2-OUT: `nest_map` and `nest_set` are not set-extensional: two lists denoting the
  same relation `R` give outputs that `OutEq` distinguishes (`run_nestMap_setext_false`,
  `run_nestSet_setext_false`). FS-11.2: "The input is a finite relation `R`".
* C-11.2-FORB: "by typing: `Tmpl.α`, `Tmpl.rz`, `Tmpl.Q`, `Dec` take no `alloc`
  argument" is false for `α`, `rz` (and `W_K`, `λ_o`): they take a state `St`, which
  carries `alloc` (`tmpl_reads_alloc`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C47.Faith

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2

/-! ## FS-11.1 script placeholders and instantiation -/

/-- C-11.1-SPH, meta-commit case ("if `κ_{k′}` is a meta-commit, it denotes the j-th
Ident of its mint list `M`"): after the `k′`-th commit, a meta-commit with mint list
`M`, `θ[k′][j] = M[j]`. (`resolveS` is not a separate definition: slots are resolved by
`instS`/`thetaGet`, row C-11.1-SPH.) -/
theorem resolveS_meta (θ : Theta) (M : List Nat) (j : Nat) :
    thetaGet (θ ++ [M.map some]) θ.length j = M[j]? := by
  simp only [thetaGet, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map]
  cases M[j]? <;> rfl

/-- C-11.1-SPH, invocation case ("it denotes the unique Ident minted by invention
clause `j`. It is ill-defined if that clause minted a number of Idents other than
one"): the per-clause entry is `some z` iff `j` is a clause and `Z` has exactly one
triple `(j, ·, z)`. -/
theorem resolveS_inv (Z : List (Nat × List Val × Nat)) (n j z : Nat) :
    (clauseIds Z n)[j]? = some (some z) ↔
      j < n ∧ ∃ t, Z.filter (fun e => decide (e.1 = j)) = [(j, t, z)] := by
  unfold clauseIds
  rw [List.getElem?_map]
  by_cases hj : j < n
  · rw [List.getElem?_range hj]
    simp only [Option.map_some, Option.some.injEq, hj, true_and]
    constructor
    · intro h
      split at h
      · rename_i e he
        cases h
        have : e.1 = j := by
          have := List.mem_filter.1 (he ▸ List.mem_singleton_self e)
          simpa using this.2
        exact ⟨e.2.1, by rw [he]; cases e; simp_all⟩
      · cases h
    · rintro ⟨t, ht⟩; rw [ht]
  · rw [List.getElem?_eq_none (by simpa using hj)]
    simp [hj]

/-- C-11.1-SPH: "otherwise the script fails": a commit with an unresolvable slot stops
the script. -/
theorem runScript_slot_fail {mr : MRun} {A : Allocator} {slots : List (Nat × Nat × Nat)} {σ : St}
    {θ : Theta} {c : SCommit} {cs : List SCommit} (h : slotsOK slots θ c.idents = false) :
    runScript mr A slots σ θ (c :: cs) = none := by
  simp [runScript, h]

/-- C-11.1-INST: "running the script from Γ yields a placeholder assignment `θ_A` and a
state `σ₀(A)`. An ill-defined placeholder, or a failed commit, is a failure of the
script": the script's commits run in order, each with A's choice, `θ` gaining the
commit's mint list (meta) or per-clause Idents (invocation); `none` iff some slot is
ill-defined or some commit is not `ok`. -/
theorem instantiate_spec {S : Spec} (mr : MRun) (Γ : St) (K : Tmpl S) (A : Allocator) :
    instantiate mr Γ K A = runScript mr A K.slots Γ [] K.script ∧
    (∀ σ θ, runScript mr A K.slots σ θ [] = some (θ, σ)) ∧
    (∀ σ θ c cs, runScript mr A K.slots σ θ (c :: cs) =
      if !slotsOK K.slots θ c.idents then none else
      match SCommit.ren (instS K.slots θ) c with
      | .mc p ops => match mr σ p ops (A.mc σ p ops) with
        | .ok σ' M => runScript mr A K.slots σ' (θ ++ [M.map some]) cs
        | _ => none
      | .inv p o args w => match invoke L0 σ p o args w (A.inv σ p o args w) with
        | .ok σ' Z _ => runScript mr A K.slots σ' (θ ++ [clauseIds Z (((findOp σ.F o).map
            (fun c => c.N.length)).getD 0)]) cs
        | _ => none) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem lookup_isSome {l : List (Nat × Nat × Nat)} {a : Nat} {b : Nat × Nat} (h : (a, b) ∈ l) :
    (l.lookup a).isSome = true := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    obtain ⟨a', b'⟩ := e
    by_cases ha : a = a'
    · subst ha; simp [List.lookup]
    · have hb : (a == a') = false := by simpa using ha
      simp only [List.lookup, hb]
      rcases List.mem_cons.1 h with h | h
      · cases h; exact absurd rfl ha
      · exact ih h

/-- C-11.1-OBJ: "Template objects have Ident constants drawn from `Alloc(Γ)` and the
script placeholders, and are instantiated by θ": an Ident written in a template is a
script slot (resolved, by `slotsOK`) or a literal; its instance is a value of θ, or the
literal itself, which lies in `Alloc(Γ)` when the template's literals do. -/
theorem inst_lits {S : Spec} (K : Tmpl S) (θ : Theta) (Γ : St) (x : Nat)
    (hlit : x ∉ K.slots.map Prod.fst → x ∈ Γ.alloc) (hdef : slotsOK K.slots θ [x] = true) :
    K.inst θ x ∈ Γ.alloc ∨ ∃ k j, thetaGet θ k j = some (K.inst θ x) := by
  simp only [slotsOK, List.all_cons, List.all_nil, Bool.and_true] at hdef
  unfold Tmpl.inst instS
  cases hl : K.slots.lookup x with
  | none =>
    left; apply hlit
    intro hm
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hm
    have := lookup_isSome hab
    rw [hl] at this; simp at this
  | some kj =>
    obtain ⟨k, j⟩ := kj
    rw [hl] at hdef
    dsimp only at hdef ⊢
    cases ht : thetaGet θ k j with
    | none => rw [ht] at hdef; simp at hdef
    | some v => exact Or.inr ⟨k, j, by simp [ht]⟩

/-! ## FS-11.2 decoders -/

/-- C-11.2-OUT, `unit`: "`()`, for any input"; charge `1`. -/
theorem run_unit (x : DV) (u : Nat) : Dec.unit.run x = .out .unit ∧ Dec.unit.charge u x = 1 := ⟨rfl, rfl⟩

/-- C-11.2-OUT, `out_k`: "the k-th relation of an `outs` list"; charge `1`. -/
theorem run_out (k : Nat) (Rs : List (List (List Val))) (u : Nat) :
    (Dec.out k).run (.rels Rs) = .rel (Rs.getD k []) ∧ (Dec.out k).charge u (.rels Rs) = 1 := ⟨rfl, rfl⟩

/-- C-11.2-OUT, `set`: "the set of tuples"; charge `‖R‖_u + 1`. -/
theorem run_set (R : List (List Val)) (u : Nat) :
    Dec.set.runQ R = .set (dedup R) ∧ SetEq (dedup R) R ∧ Dec.set.charge u (.rel R) = cellsR u R + 1 :=
  ⟨rfl, dedup_seteq R, rfl⟩

/-- C-11.2-OUT, `proj_i`: "the set of column-`i` values"; charge `‖R‖_u + 1`. -/
theorem run_proj (i : Nat) (R : List (List Val)) (u : Nat) :
    (Dec.proj i).runQ R = .set (dedup (R.map (fun t => [t.getD i .bot]))) ∧
    (Dec.proj i).charge u (.rel R) = cellsR u R + 1 := ⟨rfl, rfl⟩

/-- C-11.2-OUT, `single`: "the unique tuple, or `⊥_dec` if `|R| ≠ 1`"; charge
`‖R‖_u + 1`. (A 1-tuple is its value, `one_tuple_ident`.) -/
theorem run_single (R : List (List Val)) (u : Nat) :
    ((∀ t, (∀ v, t ≠ [v]) → dedup R = [t] → Dec.single.runQ R = .tup t) ∧
     (∀ v, dedup R = [[v]] → Dec.single.runQ R = .val v) ∧
     ((∀ t, dedup R ≠ [t]) → Dec.single.runQ R = .bot)) ∧
    Dec.single.charge u (.rel R) = cellsR u R + 1 := by
  refine ⟨⟨fun t ht h => ?_, fun v h => ?_, fun h => ?_⟩, rfl⟩
  · unfold Dec.runQ Dec.run; rw [h]
    match t, ht with
    | [], _ => rfl
    | [v], ht => exact absurd rfl (ht v)
    | _ :: _ :: _, _ => rfl
  · unfold Dec.runQ Dec.run; rw [h]; rfl
  · unfold Dec.runQ Dec.run
    split <;> first | rfl | (exfalso; simp_all)

/-- C-11.2-OUT, `one_tuple_ident`: "A 1-tuple and its single value are identified in
decoder outputs". -/
theorem one_tuple_ident (v : Val) : Dec.single.runQ [[v]] = .val v := rfl

/-- C-11.2-OUT, `bool`: "`R ≠ ∅`"; charge `1`. -/
theorem run_bool (R : List (List Val)) (u : Nat) :
    Dec.bool.runQ R = .val (.bool (decide (R ≠ []))) ∧ Dec.bool.charge u (.rel R) = 1 := by
  refine ⟨?_, rfl⟩
  cases R <;> rfl

/-- C-11.2-OUT, `seq(pos)`: "the sequence ordered by the `Int` column `pos`, with that
column dropped; `⊥_dec` if `pos` values are not distinct"; charge
`‖R‖_u + |R|·⌈log₂(|R| + 1)⌉ + 1`. -/
theorem run_seq (pos : Nat) (R : List (List Val)) (u : Nat) :
    (Dec.seq pos).runQ R = (if colDistinct pos (dedup R) then
      .seq (((dedup R).mergeSort (fun a b => decide (intKey pos a ≤ intKey pos b))).map (dropCol pos))
      else .bot) ∧
    (Dec.seq pos).charge u (.rel R) = cellsR u R + (dedup R).length * clog2 ((dedup R).length + 1) + 1 := by
  refine ⟨?_, rfl⟩
  unfold Dec.runQ Dec.run; split <;> rfl

/-- C-11.2-OUT, `sort(col)`: "the sequence ordered by the valued column `col` (Int or Str
order); `⊥_dec` if not distinct"; charge as `seq`. -/
theorem run_sort (col : Nat) (R : List (List Val)) (u : Nat) :
    (Dec.sort col).runQ R = (if colDistinct col (dedup R) then
      .seq ((dedup R).mergeSort (keyLe col)) else .bot) ∧
    (Dec.sort col).charge u (.rel R) = cellsR u R + (dedup R).length * clog2 ((dedup R).length + 1) + 1 := by
  refine ⟨?_, rfl⟩
  unfold Dec.runQ Dec.run; split <;> rfl

/-- C-11.2-OUT, `nest_map(k̄)`, charge: `‖R‖_u + |R|·⌈log₂(|R| + 1)⌉ + 1`. -/
theorem charge_nestMap (ks : List Nat) (R : List (List Val)) (u : Nat) :
    (Dec.nestMap ks).charge u (.rel R) = cellsR u R + (dedup R).length * clog2 ((dedup R).length + 1) + 1 ∧
    (Dec.nestSet ks).charge u (.rel R) = cellsR u R + (dedup R).length * clog2 ((dedup R).length + 1) + 1 :=
  ⟨rfl, rfl⟩

/-- C-11.2-OUT: "Composition `d₂ ∘ d₁` is charged `d₁`'s charge plus `d₂`'s charge on
`d₁`'s output". -/
theorem charge_comp (d2 d1 : Dec) (x : DV) (u : Nat) :
    (Dec.comp d2 d1).run x = d2.run (d1.run x) ∧
    (Dec.comp d2 d1).charge u x = d1.charge u x + d2.charge u (d1.run x) := ⟨rfl, rfl⟩

/-- `⌈log₂ n⌉` (FS-11.2's `⌈log₂(|R| + 1)⌉`): `clog2 n ≤ k ↔ n ≤ 2^k`. -/
theorem clog2_spec (n k : Nat) : clog2 n ≤ k ↔ n ≤ 2 ^ k := Quintessence.C45Cost.clog2_le_iff

/-- The two `nest_map` outputs of `run_nestMap_setext_false`, explicitly. -/
theorem run_nestMap_vec :
    (Dec.nestMap [0]).runQ [[.id 1, .int 1], [.id 2, .int 2]] =
      .map [([.id 1], [[.int 1]]), ([.id 2], [[.int 2]])] ∧
    (Dec.nestMap [0]).runQ [[.id 2, .int 2], [.id 1, .int 1]] =
      .map [([.id 2], [[.int 2]]), ([.id 1], [[.int 1]])] := ⟨rfl, rfl⟩

/-- C-11.2-OUT, `nest_map(k̄)` as FS-11.2 states it: "the map from key tuples (columns
`k̄`) to the set of remaining-column tuples" of the **relation** `R`, so the output is a
function of `R` as a set. -/
def run_nestMap_setext_stmt : Prop :=
  ∀ ks (R R' : List (List Val)), SetEq R R' → OutEq ((Dec.nestMap ks).runQ R) ((Dec.nestMap ks).runQ R')

/-- **C-11.2-OUT is FALSE for `nest_map`**: `{(a, 1), (b, 2)}` listed in two orders
gives two `OutEq`-distinct maps (`OutEq` on maps is list equality). -/
theorem run_nestMap_setext_false : ¬ run_nestMap_setext_stmt := by
  intro h
  have h1 := h [0] [[.id 1, .int 1], [.id 2, .int 2]] [[.id 2, .int 2], [.id 1, .int 1]]
    (fun x => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.comm)
  rw [run_nestMap_vec.1, run_nestMap_vec.2] at h1
  have h2 : SOut.map [([.id 1], [[.int 1]]), ([.id 2], [[.int 2]])] =
      SOut.map [([.id 2], [[.int 2]]), ([.id 1], [[.int 1]])] := h1
  injection h2 with h3
  revert h3
  decide

/-- C-11.2-OUT, `nest_set(k̄)`: "the set of the groups of `nest_map(k̄)`", a function of
`R` as a set. -/
def run_nestSet_setext_stmt : Prop :=
  ∀ ks (R R' : List (List Val)), SetEq R R' → OutEq ((Dec.nestSet ks).runQ R) ((Dec.nestSet ks).runQ R')

/-- The two `nest_set` outputs of `run_nestSet_setext_false`, explicitly. -/
theorem run_nestSet_vec :
    (Dec.nestSet [0]).runQ [[.id 1, .int 1], [.id 1, .int 2]] = .set [[.int 1, .int 2]] ∧
    (Dec.nestSet [0]).runQ [[.id 1, .int 2], [.id 1, .int 1]] = .set [[.int 2, .int 1]] := ⟨rfl, rfl⟩

/-- **C-11.2-OUT is FALSE for `nest_set`**: a group is encoded as the concatenation of
its tuples, in list order, so `{(a, 1), (a, 2)}` listed in two orders gives
`set {[1, 2]}` and `set {[2, 1]}`, which `OutEq` distinguishes. (Concatenation also
identifies the group `{(1), (2)}` with the group `{(1, 2)}`.) -/
theorem run_nestSet_setext_false : ¬ run_nestSet_setext_stmt := by
  intro h
  have h1 := h [0] [[.id 1, .int 1], [.id 1, .int 2]] [[.id 1, .int 2], [.id 1, .int 1]]
    (fun x => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.comm)
  rw [run_nestSet_vec.1, run_nestSet_vec.2] at h1
  have h2 : SetEq [[Val.int 1, .int 2]] [[.int 2, .int 1]] := h1
  have := (h2 [.int 1, .int 2]).1 (by decide)
  revert this
  decide

/-- **C-11.2-FORB is FALSE as stated** ("by typing: `Tmpl.α`, `Tmpl.rz` … take no
`alloc` argument"). `α` and `rz` take a state `St`, and a state carries `Alloc`: a
function of their type can read it. (`A1(i)` constrains `α` to `F|V_K` on K-reachable
states; nothing constrains `rz`, `W_K` or `λ_o`.) -/
theorem tmpl_reads_alloc {S : Spec} (κ : Commit) (r : S.Op × List Val) :
    ∃ rz : Theta → St → Commit → Option (S.Op × List Val), ∃ α : Theta → St → SSt,
      rz [] ⟨[], [7]⟩ κ ≠ rz [] ⟨[], []⟩ κ ∧ α [] ⟨[], [7]⟩ 0 ≠ α [] ⟨[], []⟩ 0 := by
  refine ⟨fun _ σ _ => if σ.alloc = [] then none else some r,
    fun _ σ _ => if σ.alloc = [] then [] else [[]], ?_, ?_⟩ <;> simp

/-! ## FS-13 -/

/-- C-13-SIG (by `rfl`): `Σ_S` is "the class of finite `τ_S`-structures that satisfy
every sentence of `Inv_S`" (§3 conventions). A `τ_S`-structure has only `τ_S`'s
relations, with tuples of their column sorts (FS-13: "valued sorts drawn from the
storable sorts"), which are the first two conjuncts. -/
theorem Sigma_def (S : Spec) (s : SSt) :
    S.Sigma s ↔ (∀ r, r ∉ S.rels → s r = []) ∧
      (∀ r ∈ S.rels, ∀ t ∈ s r, sortsMatch (S.sorts r) t = true) ∧ ∀ I ∈ S.inv, holdsS I s = true :=
  Iff.rfl

/-! ## FS-14 run classes -/

/-- C-14-RUNS, `Runs_frozen`: "every finite sequence of admitted commits from `σ₀`, by
**any** principals, `p_K` included, under allocator A". -/
theorem runs_frozen (pK : Nat) (VK : List Nat) (A : Allocator) (σ : St) (κ : Commit) :
    C45.allowedCR .frozen pK VK A σ κ := C45.allowedCR_frozen

/-- C-14-RUNS, `Runs_owner`: "`p_K` performs none of the following, each read on the
**resolved** batch": a commit is excluded iff it is a meta-commit by `p_K` whose
resolved batch (for A's choice) contains an excluded operation. -/
theorem runs_owner (pK : Nat) (VK : List Nat) (A : Allocator) (σ : St) :
    (∀ p o args w, C45.allowedCR .owner pK VK A σ (.inv p o args w)) ∧
    ∀ p ops, (¬ C45.allowedCR .owner pK VK A σ (.mc p ops) ↔
      p = pK ∧ ∀ ops', resolveR ops (A.mc σ p ops) = .ok ops' →
        ∃ op ∈ ops', opExcluded VK σ (.base (C45.MetaOp.toP op))) := by
  refine ⟨fun _ _ _ _ => trivial, fun p ops => ?_⟩
  simp only [C45.allowedCR, C45.opExcludedR, reduceCtorEq, false_or, not_or, ne_eq, Classical.not_not]

/-- C-14-RUNS, the excluded operations on a resolved batch: "an MO3 or MO4 with
`r ∈ V_K`; an MO5 whose new guard has `scope ∩ V_K ≠ ∅`; an MO6 of a guard with
`scope ∩ V_K ≠ ∅`; an MO7 with `H ∩ V_K ≠ ∅`; an MO8 of a grant with `H ∩ V_K ≠ ∅`"
(the guard and grant of MO6, MO8 read at the commit's pre-state; one created earlier
in the same batch is excluded at its own MO5/MO7). -/
theorem runs_owner_ops (VK : List Nat) (σ : St) (op : MetaOp Formula Query) :
    opExcluded VK σ (.base (C45.MetaOp.toP op)) ↔
      match op with
      | .seal r _ => r ∈ VK
      | .unseal r _ => r ∈ VK
      | .installGuard _ code _ => ∃ h ∈ scope L0 code, h ∈ VK
      | .removeGuard c => ∃ q g κ, guardOf σ.F c = some (q, g, κ) ∧ ∃ h ∈ scope L0 κ, h ∈ VK
      | .grant _ _ H _ _ _ _ => ∃ h ∈ H, h ∈ VK
      | .revoke g => ∃ e, grantOf σ.F g = some e ∧ ∃ h ∈ e.H, h ∈ VK
      | _ => False := by
  have key : ∀ H : List Nat, (∃ h, (∃ a, a ∈ H ∧ PH.lit a = h) ∧ ∃ x, h = PH.lit x ∧ x ∈ VK) ↔
      ∃ h, h ∈ H ∧ h ∈ VK := by
    intro H; constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, x, hx, hxv⟩; cases hx; exact ⟨a, ha, hxv⟩
    · rintro ⟨a, ha, hav⟩; exact ⟨_, ⟨a, ha, rfl⟩, a, rfl, hav⟩
  cases op <;> simp [C45.MetaOp.toP, opExcluded]
  all_goals exact key _

namespace Cex

/-- `¬∃x. h^post(x)` for head 7. -/
def noPost7' : Formula := .neg (.ex 0 .ident (.rel (.post 7) [.var 0]))

/-- A state where head 7 is guarded by `p_K = 1`'s own guard 9. -/
def σMO6 : St := ⟨[.rel 7 1 .owner [.ident], .guard 9 1 SELF noPost7'], [0, 1, 2, 3, 4, 5, 6, 7, 9]⟩

/-- C-14-RUNS vector `runs_owner_mo6`: in owner mode, `p_K`'s MO6 of a guard whose scope
meets `V_K = {7}` is outside `Runs_owner` (for every allocator), while another
principal's is not. -/
theorem runs_owner_mo6 (A : Allocator) :
    ¬ C45.allowedCR .owner 1 [7] A σMO6 (.mc 1 [.base (.removeGuard (.lit 9))]) ∧
    C45.allowedCR .owner 1 [7] A σMO6 (.mc 2 [.base (.removeGuard (.lit 9))]) := by
  refine ⟨fun hall => ?_, Or.inr (Or.inl (by decide))⟩
  simp only [C45.allowedCR, C45.opExcludedR] at hall
  rcases hall with h | h | h
  · cases h
  · exact h rfl
  apply h
  intro ops' h
  simp [resolveR, resolveGoR, resolveOneR, resolveOne, PH.res, MetaOpR.nMints, MetaOpP.nMints] at h
  subst h
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  show ∃ q g κ, guardOf σMO6.F 9 = some (q, g, κ) ∧ ∃ h ∈ scope L0 κ, h ∈ [7]
  exact ⟨1, SELF, noPost7', by decide, 7, by decide, by simp⟩

end Cex

/-- C-14-KR: "A state is **K-reachable** if some run in `Runs_τ(σ₀(A), A)` reaches it":
`KReachR` is the reflexive-transitive closure of "one admitted commit, under A's
choice, allowed in `Runs_τ`". -/
theorem KReach_spec (mr : MRun) (A : Allocator) (τ : Mode) (pK : Nat) (VK : List Nat) (σ₀ σ : St) :
    C45.KReachR mr A τ pK VK σ₀ σ ↔
      Star (fun σ σ' => ∃ κ outs, C45.allowedCR τ pK VK A σ κ ∧ runC mr A σ κ = some (σ', outs)) σ₀ σ := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | step _ ha hr ih => exact .tail ih ⟨_, _, ha, hr⟩
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hs ih => obtain ⟨κ, outs, ha, hr⟩ := hs; exact .step ih ha hr

/-! ## FS-14 A0–A5, T1, T2, item by item -/

section Items
variable {S : Spec} (K : Tmpl S)

/-- A0(i): "Every `κ_k` is admitted" (the script runs from Γ without failure). -/
def A0i (mr : MRun) (Γ : St) (A : Allocator) (θ : Theta) (σ₀ : St) : Prop :=
  instantiate mr Γ K A = some (θ, σ₀)
/-- A0(ii): "`α(θ, σ₀) = π₀·init` for some permutation `π₀`". -/
def A0ii (θ : Theta) (σ₀ : St) : Prop := ∃ π, Perm π ∧ SEq (K.alpha θ σ₀) (S.init.ren π)
/-- A0(iii): "`V_K[θ]` was minted by the script, with mode τ, owned by `p_K`". -/
def A0iii (θ : Theta) (Γ σ₀ : St) (τ : Mode) : Prop :=
  ∀ h ∈ K.VKθ θ, (∃ s, Fact.rel h K.pK τ s ∈ σ₀.F) ∧ h ∈ σ₀.alloc ∧ h ∉ Γ.alloc
/-- A0(iv): "At `σ₀`, every `SEAL(h, o)` with `h ∈ V_K` names a program installed by the
script". -/
def A0iv (θ : Theta) (Γ σ₀ : St) : Prop :=
  ∀ h ∈ K.VKθ θ, ∀ o, Fact.seal h o ∈ σ₀.F → o ∉ Γ.alloc ∧ ∃ q c, Fact.op o q c ∈ σ₀.F
/-- A0(v): "If `ν = strict`, no `GRANT` with `H ∩ V_K ≠ ∅` exists at `σ₀`". -/
def A0v (θ : Theta) (σ₀ : St) (ν : Nu) : Prop :=
  ν = .strict → ∀ g a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ σ₀.F → ∀ h ∈ H, h ∉ K.VKθ θ

/-- C-14-A0: `AccR`'s installation conjuncts are A0(i)–(v), one per item. -/
theorem A0_iff (mr : MRun) (Γ : St) (A : Allocator) (θ : Theta) (σ₀ : St) (τ : Mode) (ν : Nu) :
    (instantiate mr Γ K A = some (θ, σ₀) ∧ A0 K θ Γ σ₀ τ ν) ↔
      A0i K mr Γ A θ σ₀ ∧ A0ii K θ σ₀ ∧ A0iii K θ Γ σ₀ τ ∧ A0iv K θ Γ σ₀ ∧ A0v K θ σ₀ ν :=
  ⟨fun ⟨h0, h⟩ => ⟨h0, h.init, h.vk, h.seals, h.strictG⟩, fun ⟨h0, h1, h2, h3, h4⟩ => ⟨h0, ⟨h1, h2, h3, h4⟩⟩⟩

/-- A1(i): "`α(θ, σ)` depends only on `F|V_K[θ]`". -/
def A1i (θ : Theta) : Prop :=
  ∀ σ σ' : St, (∀ h ∈ K.VKθ θ, SetEq (rows σ.F h) (rows σ'.F h)) → SEq (K.alpha θ σ) (K.alpha θ σ')
/-- A1(ii): "It is defined on every K-reachable state" (as a member of `Σ_S`). -/
def A1ii (θ : Theta) (reach : St → Prop) : Prop := ∀ σ, reach σ → S.Sigma (K.alpha θ σ)
/-- A1(iii): "`α(π∘θ, π·σ) = π·α(θ, σ)` for every permutation π fixing `Alloc(Γ) ∪ Gen`
pointwise". -/
def A1iii (θ : Theta) (Γ : St) : Prop :=
  ∀ π, Perm π → (∀ i ∈ Γ.alloc ++ genesisIds, π i = i) → ∀ σ : St,
    SEq (K.alpha (θ.map (List.map (Option.map π))) (State.ren π σ)) ((K.alpha θ σ).ren π)
/-- A1(iv): "`ents(α(θ, σ)) ⊆` the Idents at value positions of `F|V_K` that are not
registered heads". -/
def A1iv (θ : Theta) (reach : St → Prop) : Prop :=
  ∀ σ, reach σ → ∀ e ∈ S.ents (K.alpha θ σ),
    (∃ h ∈ K.VKθ θ, ∃ vs ∈ rows σ.F h, Val.id e ∈ vs) ∧ relOf σ.F e = none

/-- C-14-A1: `A1` is A1(i)–(iv), one per item. -/
theorem A1_iff (θ : Theta) (Γ : St) (reach : St → Prop) :
    A1 K θ Γ reach ↔ A1i K θ ∧ A1ii K θ reach ∧ A1iii K θ Γ ∧ A1iv K θ reach :=
  ⟨fun h => ⟨h.local_, h.defined, h.equiv, h.ents⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- C-14-A2 (`A2_def`): "For every K-reachable σ and every admitted commit `κ : σ → σ′`
in `Runs_τ`: if `rz(σ, κ) = stutter`, then `α(θ, σ′) = α(θ, σ)`; otherwise
`rz(σ, κ) = (o, arg)` with `idents(arg) ⊆ Alloc(σ)`, and some success outcome
`(s′, ret) ∈ o(α(θ, σ), arg)` has `s′ = α(θ, σ′)`. If κ is an invocation of `τ(o)[θ]` on
`in(arg)`, then `rz(σ, κ) = (o, arg)`, and `dec_o(outs) = ret` for that outcome." -/
theorem A2_def (θ : Theta) (mr : MRun) (A : Allocator) (τ : Mode) (reach : St → Prop) :
    C45.A2R K θ mr A τ reach ↔
      ∀ σ, reach σ → ∀ κ σ' outs, C45.allowedCR τ K.pK (K.VKθ θ) A σ κ → runC mr A σ κ = some (σ', outs) →
        (K.rz θ σ κ = none → SEq (K.alpha θ σ') (K.alpha θ σ)) ∧
        (∀ o arg, K.rz θ σ κ = some (o, arg) → (∀ i ∈ argIds arg, i ∈ σ.alloc) ∧
          ∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret) ∧ SEq s' (K.alpha θ σ') ∧
            (K.IsTau θ κ o arg → OutEq ((K.decO o).runO outs) ret)) ∧
        (∀ o arg, K.IsTau θ κ o arg → K.rz θ σ κ = some (o, arg)) := Iff.rfl

/-- A3(a) with (c), at one `σ, o, arg`: "if `o(s, arg)` contains a success, then
`invoke(p, τ(o)[θ], in(arg), W_K(θ, σ, arg))` returns `ok`" (for every admissible choice;
an inadmissible one is not a core result), "here `p` is the principal in `arg` if S has
one, and otherwise every principal"; (c) "if `ν = up-to-veto`, [it] may instead fail
with `veto(B, V)`, where every member of `B ∪ V` is a guard under a grant whose `H` meets
`V_K`". -/
def A3ac (θ : Theta) (ν : Nu) (σ : St) (o : S.Op) (arg : List Val) : Prop :=
  (∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret)) → ∀ p, prinOK S o arg p → ∀ zf,
    (∃ σ' Z outs, invoke L0 σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg) zf = .ok σ' Z outs) ∨
    invoke L0 σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg) zf = .inadmissible ∨
    (ν = .upToVeto ∧ K.vetoByGrant θ σ (invoke L0 σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg) zf))

/-- A3(b): "if `o(s, arg) = {fail ℓ}`, then every invocation of `τ(o)[θ]` on `in(arg)`
fails with a label in `λ_o(ℓ) ∪ Λ_w`, and the one with witness `W_K(θ, σ, arg)` fails with
a label in `λ_o(ℓ)`". -/
def A3b (θ : Theta) (σ : St) (o : S.Op) (arg : List Val) : Prop :=
  ∀ ℓ, S.ops o (K.alpha θ σ) arg (.fail ℓ) →
    (∀ p w zf, invoke L0 σ p (K.inst θ (K.tau o)) (K.inp o arg) w zf = .inadmissible ∨
      K.lam o ℓ (invoke L0 σ p (K.inst θ (K.tau o)) (K.inp o arg) w zf) ∨
      K.LamW (invoke L0 σ p (K.inst θ (K.tau o)) (K.inp o arg) w zf)) ∧
    (∀ p zf, invoke L0 σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg) zf = .inadmissible ∨
      K.lam o ℓ (invoke L0 σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg) zf))

/-- C-14-A3: "For every K-reachable σ, every `o`, and every `arg ∈ Arg_o` with
`idents(arg) ⊆ Alloc(σ)`": (a) with (c), and (b). -/
theorem A3_def (θ : Theta) (ν : Nu) (reach : St → Prop) :
    A3 K θ ν reach ↔ ∀ σ, reach σ → ∀ o arg, sortsMatch (S.argS o) arg = true →
      (∀ i ∈ argIds arg, i ∈ σ.alloc) → A3ac K θ ν σ o arg ∧ A3b K θ σ o arg := Iff.rfl

/-- C-14-A4: "For each observer `q`, every K-reachable σ, and every `arg` with
`idents(arg) ⊆ Alloc(σ)`: `dec_q(evalQ(Q_q[θ], F|V_K, in(arg))) = q(α(θ, σ), arg)`". -/
theorem A4_def (θ : Theta) (reach : St → Prop) :
    A4 K θ reach ↔ ∀ σ, reach σ → ∀ q arg, sortsMatch (S.argQ q) arg = true →
      (∀ i ∈ argIds arg, i ∈ σ.alloc) →
      OutEq ((K.decQ q).runQ (evalQ (Query.ren (K.inst θ) (K.Q q)) (progS σ.F (K.VKθ θ))
        (obsParams (K.inpQ q arg)))) (S.obs q (K.alpha θ σ) arg) := Iff.rfl

/-- C-14-A5: "Every Ident in `ents(α(θ, σ′)) \ ents(α(θ, σ))` must be allowed by the
realised outcome." -/
theorem A5_def (θ : Theta) (mr : MRun) (A : Allocator) (τ : Mode) (reach : St → Prop) :
    C45.A5R K θ mr A τ reach ↔
      ∀ σ, reach σ → ∀ κ σ' outs, C45.allowedCR τ K.pK (K.VKθ θ) A σ κ → runC mr A σ κ = some (σ', outs) →
        ∀ e ∈ S.ents (K.alpha θ σ'), e ∉ S.ents (K.alpha θ σ) →
          ∃ o arg s' ret, K.rz θ σ κ = some (o, arg) ∧ S.ops o (K.alpha θ σ) arg (.ok s' ret) ∧
            SEq s' (K.alpha θ σ') ∧ e ∈ S.ents s' := Iff.rfl

/-- C-14-T1: "There is an injective head map template `η : τ_S-relations → V_K` with
`R^{α(θ,σ)} = F|η(R)[θ]`. If `τ_S` has an entity-sorted column, there is a designated
`E ∈ η(τ_S)` and column `j_E` with `ents(α(θ, σ)) = {x : x is at column j_E of some fact
of F|E}`. `V_S := η(τ_S)`." -/
theorem T1_def (θ : Theta) (reach : St → Prop) :
    T1 K θ reach ↔
      (K.VS θ).Nodup ∧ (∀ h ∈ K.VS θ, h ∈ K.VKθ θ) ∧
      (∀ σ, reach σ → ∀ r ∈ S.rels, SetEq (K.alpha θ σ r) (rows σ.F (K.inst θ (K.eta r)))) ∧
      (∀ E j, K.entCol = some (E, j) → E ∈ S.rels ∧ ∀ σ, reach σ → ∀ x,
        x ∈ S.ents (K.alpha θ σ) ↔ ∃ vs ∈ rows σ.F (K.inst θ (K.eta E)), vs[j]? = some (.id x)) ∧
      ((∃ r ∈ S.rels, Srt.ident ∈ S.sorts r) → K.entCol.isSome = true) :=
  ⟨fun h => ⟨h.inj, h.sub, h.rel, h.ent, h.entNeeded⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- T2's state obligation: "a **state constraint** with the recorded obligation
`c ⇒ η(I)^post`, valid over all finite fact sets". -/
def T2state (θ : Theta) (I κ : Formula) : Prop :=
  Formula.stateC κ = true ∧ ∀ F, eval κ (postS F) p0 = true → holdsPlain (Formula.ren (K.etaF θ) I) F = true

/-- T2's transition obligation: "`η(I)(pre) ∧ c(pre, post) ⇒ η(I)(post)`, valid over all
pairs of finite fact sets `(F, F′)`. Here `c(pre, post)` is evaluated on step 9's
structure for `(F, F′)` (`ins = F′ \ F`, `del = F \ F′`) for every principal and every
`invoked`." -/
def T2trans (θ : Theta) (I κ : Formula) : Prop :=
  ∀ F F' p o, holdsPlain (Formula.ren (K.etaF θ) I) F = true →
    eval κ (conS F F' (F.filter (fun f => decide (f ∉ F'))) (F'.filter (fun f => decide (f ∉ F))))
      (conParams p o) = true →
    holdsPlain (Formula.ren (K.etaF θ) I) F' = true

/-- C-14-T2 (`T2trans_def`): "Each `I ∈ Inv_S`, translated along η to `η(I)`, is
enforced by a constraint `c ∈ C_K` with `heads(η(I)) ⊆ scope(c)`, which is either a state
constraint … or a transition constraint …". -/
theorem T2trans_def (θ : Theta) (σ₀ : St) :
    T2 K θ σ₀ ↔ ∀ I ∈ S.inv, ∃ c κ, Fact.guard c K.pK SELF κ ∈ σ₀.F ∧ (∀ h ∈ scope L0 κ, h ∈ K.VKθ θ) ∧
      (∀ h ∈ scope L0 (Formula.ren (K.etaF θ) I), h ∈ scope L0 κ) ∧
      (T2state K θ I κ ∨ T2trans K θ I κ) := Iff.rfl

end Items

/-! ## §3 subjects -/

/-- S-KV vector `SKV_inv`: `Inv_KV = [∀k ∀v ∀v′. (Map(k, v) ∧ Map(k, v′)) → v = v′]`
holds of `{Map("a", "b")}` and fails on `{Map("a", "b"), Map("a", "c")}`. -/
theorem SKV_inv :
    SKV.inv = [invKV] ∧
    holdsS invKV (fun r => if r = MAPR then [[.str [97], .str [98]]] else []) = true ∧
    holdsS invKV (fun r => if r = MAPR then [[.str [97], .str [98]], [.str [97], .str [99]]] else []) = false := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide

/-- S-KV vector `SKV_ops`: `put("a", "b")` on the empty map gives `{Map("a", "b")}`;
`remove("a")` on the empty map gives `absent`, and only `absent`. -/
theorem SKV_ops :
    SKV.ops .put (fun _ => []) [.str [97], .str [98]]
      (.ok (kvPut (fun _ => []) (.str [97]) (.str [98])) .unit) ∧
    kvPut (fun _ => []) (.str [97]) (.str [98]) MAPR = [[.str [97], .str [98]]] ∧
    SKV.ops .remove (fun _ => []) [.str [97]] (.fail 0) ∧
    ∀ out, SKV.ops .remove (fun _ => []) [.str [97]] out → out = .fail 0 := by
  refine ⟨kvPut_spec _ _ _, rfl, ⟨_, rfl, Or.inl ⟨by simp, rfl⟩⟩, fun out h => ?_⟩
  obtain ⟨k, hk, (⟨-, h⟩ | ⟨⟨v, hv⟩, -⟩)⟩ := h
  · exact h
  · simp at hv

open Quintessence.C44.Acc2 in
/-- S-TB vector: "`dup` iff some `Row(·, key, ·)`": `insert(key, val)` on a state with a
row for `key` has exactly the outcome `dup`. -/
theorem STB_insert_dup (s : SSt) (r k v v' : Val) (hrow : [r, k, v'] ∈ s ROW) (out : Outcome) :
    STB.ops .insert s [k, v] out ↔ out = .fail DUP := by
  constructor
  · rintro ⟨k1, v1, h, (⟨-, ho⟩ | ⟨hn, -⟩)⟩
    · exact ho
    · simp only [List.cons.injEq, and_true] at h
      obtain ⟨rfl, rfl⟩ := h
      exact absurd ⟨r, v', hrow⟩ hn
  · rintro rfl
    exact ⟨k, v, rfl, Or.inl ⟨⟨r, v', hrow⟩, rfl⟩⟩

open Quintessence.C44.AccGR in
/-- S-GR vector: "`absent` iff `u ∉ ents(s)` or `v ∉ ents(s)`": `addEdge` with an
absent endpoint has exactly the outcome `absent`. -/
theorem SGR_addEdge_absent (s : SSt) (a b : Nat) (l : Str) (hab : a ∉ gEnts s ∨ b ∉ gEnts s)
    (out : Outcome) : SGR.ops .addEdge s [.id a, .str l, .id b] out ↔ out = .fail 0 := by
  constructor
  · rintro ⟨a1, l1, b1, h, (⟨-, ho⟩ | ⟨ha, hb, -⟩)⟩
    · exact ho
    · simp only [List.cons.injEq, Val.id.injEq, Val.str.injEq, and_true] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rcases hab with h | h
      · exact absurd ha h
      · exact absurd hb h
  · rintro rfl
    exact ⟨a, l, b, rfl, Or.inl ⟨fun ⟨ha, hb⟩ => hab.elim (· ha) (· hb), rfl⟩⟩

open Quintessence.C44.AccGR in
/-- S-GR vector: "`s ∪ {Edge(u, l, v)}` (unchanged if already present)": a repeated
`addEdge` leaves the state unchanged (as a set). -/
theorem SGR_addEdge_idem (s s' : SSt) (a b : Nat) (l : Str) (ret : SOut)
    (hmem : [.id a, .str l, .id b] ∈ s EDGE) (h : SGR.ops .addEdge s [.id a, .str l, .id b] (.ok s' ret)) :
    SEq s' s := by
  obtain ⟨a1, l1, b1, he, (⟨-, ho⟩ | ⟨-, -, s1, ho, hE, hfr⟩)⟩ := h
  · cases ho
  · simp only [List.cons.injEq, Val.id.injEq, Val.str.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    cases ho
    intro r
    by_cases hr : r = EDGE
    · subst hr
      intro t
      rw [hE t]
      constructor
      · rintro (h | rfl)
        · exact h
        · exact hmem
      · exact Or.inl
    · exact hfr r (by simpa using hr)

/-- Strictly sorted lists with the same members are equal (for an irreflexive,
transitive relation). -/
theorem eq_of_perm_of_pairwise {lt : Nat → Nat → Prop} (irr : ∀ a, ¬ lt a a)
    (trans : ∀ a b c, lt a b → lt b c → lt a c) :
    ∀ {l1 l2 : List Nat}, l1.Perm l2 → l1.Pairwise lt → l2.Pairwise lt → l1 = l2
  | [], l2, hp, _, _ => List.Perm.nil_eq hp
  | a :: l1, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: l1, b :: l2, hp, h1, h2 => by
    have hab : a = b := by
      refine Classical.byContradiction fun hne => ?_
      have ha : a ∈ l2 := by
        have := hp.mem_iff.1 List.mem_cons_self
        rcases List.mem_cons.1 this with h | h
        · exact absurd h hne
        · exact h
      have hb : b ∈ l1 := by
        have := hp.mem_iff.2 List.mem_cons_self
        rcases List.mem_cons.1 this with h | h
        · exact absurd h.symm hne
        · exact h
      have hba := (List.pairwise_cons.1 h2).1 a ha
      have hab := (List.pairwise_cons.1 h1).1 b hb
      exact irr a (trans _ _ _ hab hba)
    subst hab
    rw [eq_of_perm_of_pairwise irr trans hp.cons_inv (List.pairwise_cons.1 h1).2 (List.pairwise_cons.1 h2).2]

/-- S-CL: "Parameterised by **any** fixed total order `≺` on Ident … `list()`: the
sequence of `ents(s)`, increasing in `≺`": sorting by a strict total order `lt` is a
`ListFn`, so `SCl (sortBy lt)` is `S_cl^≺` (the instance `<` is `srtLt`,
`not_acc_cl_lt`). -/
def sortBy (lt : Nat → Nat → Bool) (l : List Nat) : List Nat :=
  (dedup l).mergeSort (fun a b => !lt b a)

theorem listFn_sort (lt : Nat → Nat → Bool) (irr : ∀ a, lt a a = false)
    (trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (total : ∀ a b, a ≠ b → lt a b = true ∨ lt b a = true) :
    Quintessence.C44.ThG.ListFn (sortBy lt) ∧
    ∀ l, (sortBy lt l).Pairwise (fun a b => lt a b = true) := by
  have hle_trans : ∀ a b c, (!lt b a) = true → (!lt c b) = true → (!lt c a) = true := by
    intro a b c h1 h2
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at *
    by_cases hca : lt c a = true
    · by_cases hab : a = b
      · subst hab; exact absurd hca (by simp [h2])
      · rcases total a b hab with h | h
        · exact absurd (trans _ _ _ hca h) (by simp [h2])
        · rw [h] at h1; cases h1
    · simpa using hca
  have hle_total : ∀ a b, ((!lt b a) || (!lt a b)) = true := by
    intro a b
    cases hba : lt b a
    · simp
    · cases hab : lt a b
      · simp
      · have := trans _ _ _ hab hba; rw [irr] at this; cases this
  have hsorted : ∀ l, (sortBy lt l).Pairwise (fun a b => lt a b = true) := by
    intro l
    have hp := List.pairwise_mergeSort hle_trans hle_total (dedup l)
    have hnd : (sortBy lt l).Nodup :=
      (List.mergeSort_perm (dedup l) _).nodup_iff.2 (nodup_dedup l)
    unfold sortBy at hnd ⊢
    have := List.Pairwise.and hp hnd
    refine this.imp ?_
    intro a b ⟨h1, h2⟩
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h1
    rcases total a b h2 with h | h
    · exact h
    · rw [h] at h1; cases h1
  refine ⟨⟨fun l l' h => ?_, fun l => ⟨?_, ?_⟩⟩, hsorted⟩
  · apply eq_of_perm_of_pairwise (lt := fun a b => lt a b = true) (by simp [irr]) trans _ (hsorted l) (hsorted l')
    refine ((List.mergeSort_perm (dedup l) _).trans ?_).trans (List.mergeSort_perm (dedup l') _).symm
    exact dedup_perm h
  · intro x
    unfold sortBy
    rw [(List.mergeSort_perm (dedup l) _).mem_iff, mem_dedup]
  · unfold sortBy
    exact (List.mergeSort_perm (dedup l) _).nodup_iff.2 (nodup_dedup l)

end Quintessence.C47.Faith
