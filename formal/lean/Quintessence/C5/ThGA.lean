import Quintessence.C5.ThG

/-!
# RC-20 (Th-G) over FS-0's allocator class: conjugation closure, clean G1b form, non-vacuity

Status: **Machine-checked** (phase 6). Spec: `foundations/candidates/C-5.4.md` Δ0 ("the rest of
FS-0 (placeholders, allocator, admissible choice) is unchanged from C-4.12 FS-0"), FS-14 (A1, A4),
FS-15 G1b, §3.3 RC-20. C-4.12 originals: `C411/Alloc.lean` (`AdmAllocC`, `Alloc0C`,
`admAllocC_A0C`), `C44/Accommodation2/ThGRen.lean` (`conjA`, `conj_inv`, `conj_mc`,
`admAlloc_conj`), `C413/ThGE.lean` (`AdmE`, `admE_conj`, `thG_obsE`, `thG_obs_cleanE`,
`thG_kv_nonvacuousE`).

* `Adm5 L` — **FS-0's allocator class on C-5's machine** (C-4.12 `AdmE` with C-5's
  `metaCommitP`/`invoke`): every meta-commit choice passes `admissibleMP`, and no invocation choice
  is `inadmissible`. `Alloc05` is a member (`adm5_Alloc05`, C-4.12 `admAllocC_A0C`), so the class
  is non-empty.
* `LInv R R'` — two logic renamings for π and ρ that are mutually inverse (on Idents, formulas,
  queries); round trips `LInv.st_rt`, `LInv.mopP_rt`, …; `conjA5 R' π A`, the π-conjugate of `A`
  (C-4.12 `conjA`, with ρ in place of `linv π`).
* **`LInv.conj5`** (`conjA5` is a π-conjugate of `A` in the sense of `ThG.Conj5`) and
  **`LInv.adm5_conj`** (FS-0's class is closed under conjugation; C-4.12 `admE_conj`). So the
  hypotheses `hA'`/`hc` of `thG_obs5` are discharged: **`thG_obsA5`** (generic), **`thG_obsA5_L5E`**
  (L₅/E₅: π a permutation fixing `Gen`, no other hypothesis on allocators).
* `ObsResp5`, `A1e5`, `AccObsA5` — the G1b clean form needs FS-14 A1(iii) (α equivariant);
  **`thG_obs_cleanA5`**, **`thG_obs_cleanA5_L5E`** (C-4.12 `thG_obs_cleanE`).
* **Over domains** (Δ6): `A4D_5`, `AccObsD5`, **`thG_obsD5`**, `domD1`, `domD1_closed` (NO-2 via
  `d1_equivariant`), **`thG_obsD5_L5E`** (A4 required only on `arg ∈ Dom_q` for a D1 domain guard).
* **Non-vacuity** (`thG_nonvacuous5`): spec `S1` (one unary `Int` relation, observer "the
  relation as a set"), template `K1` (script: one `REGISTER`, minting the head; observer query
  `{x : R_h(x)}` over the minted head), class `Adm5` (non-empty), Γ = genesis; `accObsA5_K1`
  proves every hypothesis of `thG_obs_cleanA5_L5E` for **every** allocator of the class; on the
  concrete run (`instantiate5 … Alloc05 = some ([[7]], σ1)`, by `rfl`) the swap π = (7 5000) moves
  the installed state (`π·σ1 ≠ σ1`, by `decide`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct dedup SetEq renLL genesisIds PH Mode mem_dedup nodup_dedup)
open Quintessence.C43.P2 (Spec SSt SOut OutEq Dec SEq Outcome)

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-! ## FS-0's allocator class -/

/-- **FS-0's allocator class on C-5's machine** (C-4.12 `AdmE`/`AdmAllocC`): every meta-commit
choice is admissible (`admissibleMP`: fresh, of the right length), and no invocation choice makes
`invoke` return `inadmissible`. -/
def Adm5 (L : Logic5 Fm Qm) (A : Alloc5 Fm Qm) : Prop :=
  (∀ σ p ops, admissibleMP L σ ops (A.mc σ p ops) = true) ∧
  ∀ σ p o args w, invoke L σ p o args w (A.inv σ p o args w) ≠ .inadmissible

/-! ## Round trips -/

section RT
variable {π ρ : Nat → Nat} (h : ∀ i, ρ (π i) = i)
include h

theorem val_rt5 (v : Val) : Val.ren ρ (Val.ren π v) = v := by
  rw [C43.Val.ren_comp]
  have : ρ ∘ π = @_root_.id Nat := funext h
  rw [this, C43.Val.ren_id]

theorem vals_rt5 : ∀ vs : List Val, (vs.map (Val.ren π)).map (Val.ren ρ) = vs
  | [] => rfl
  | v :: vs => by simp only [List.map_cons, val_rt5 h, vals_rt5 vs]

theorem renLL_rt5 : ∀ R : List (List Val), renLL ρ (renLL π R) = R
  | [] => rfl
  | t :: R => by
    have := renLL_rt5 R
    simp only [renLL, List.map_cons] at this ⊢
    rw [vals_rt5 h, this]

theorem aval_rt5 (a : AVal) : AVal.ren ρ (AVal.ren π a) = a := by
  cases a with
  | atom v => simp only [AVal.ren, val_rt5 h]
  | rel R => simp only [AVal.ren, renLL_rt5 h]

theorem avals_rt5 : ∀ as : List AVal, (as.map (AVal.ren π)).map (AVal.ren ρ) = as
  | [] => rfl
  | a :: as => by simp only [List.map_cons, aval_rt5 h, avals_rt5 as]

theorem wren_rt5 : ∀ w : List (Nat × List Val), wren5 ρ (wren5 π w) = w
  | [] => rfl
  | e :: w => by
    have := wren_rt5 w
    simp only [wren5, List.map_cons] at this ⊢
    rw [vals_rt5 h, this]

theorem Tg_rt5 (e : Nat × List Val) : Tg5 ρ (Tg5 π e) = e := by
  simp only [Tg5, vals_rt5 h]

theorem ph_rt5 (x : PH) : PH.ren ρ (PH.ren π x) = x := by
  cases x <;> simp [PH.ren, h]

theorem phs_rt5 : ∀ H : List PH, (H.map (PH.ren π)).map (PH.ren ρ) = H
  | [] => rfl
  | x :: H => by simp only [List.map_cons, ph_rt5 h, phs_rt5 H]

theorem nats_rt5 : ∀ l : List Nat, (l.map π).map ρ = l
  | [] => rfl
  | x :: l => by simp only [List.map_cons, h, nats_rt5 l]

theorem theta_rt5 (θ : Theta5) : thetaRen5 ρ (thetaRen5 π θ) = θ := by
  induction θ with
  | nil => rfl
  | cons l θ ih => simp only [thetaRen5, List.map_cons] at ih ⊢; rw [nats_rt5 h, ih]

end RT

/-- Two logic renamings, for π and ρ, mutually inverse on Idents, formulas and queries. -/
structure LInv {L : Logic5 Fm Qm} {π ρ : Nat → Nat} (R : LRen L π) (R' : LRen L ρ) : Prop where
  ρπ : ∀ i, ρ (π i) = i
  πρ : ∀ i, π (ρ i) = i
  F1 : ∀ φ, R'.rF (R.rF φ) = φ
  F2 : ∀ φ, R.rF (R'.rF φ) = φ
  Q1 : ∀ q, R'.rQ (R.rQ q) = q
  Q2 : ∀ q, R.rQ (R'.rQ q) = q

namespace LInv
variable {L : Logic5 Fm Qm} {π ρ : Nat → Nat} {R : LRen L π} {R' : LRen L ρ} (hI : LInv R R')
include hI

theorem symm : LInv R' R := ⟨hI.πρ, hI.ρπ, hI.F2, hI.F1, hI.Q2, hI.Q1⟩

theorem inj : ∀ a b, π a = π b → a = b := fun a b e => by rw [← hI.ρπ a, ← hI.ρπ b, e]

theorem code_rt (c : Code Fm Qm) : R'.code (R.code c) = c := by
  cases c with
  | mk Asig W Rd Wsig β G N Dl In Out =>
    simp only [LRen.code, List.map_map, Function.comp_def, hI.ρπ, hI.F1, hI.Q1, List.map_id']

theorem fact_rt (f : Fact Fm Qm) : R'.fact (R.fact f) = f := by
  cases f <;> simp only [LRen.fact, hI.ρπ, hI.F1, hI.code_rt, vals_rt5 hI.ρπ, nats_rt5 hI.ρπ]

theorem facts_rt : ∀ F : List (Fact Fm Qm), (F.map R.fact).map R'.fact = F
  | [] => rfl
  | f :: F => by simp only [List.map_cons, hI.fact_rt, facts_rt F]

theorem st_rt (σ : State Fm Qm) : R'.st (R.st σ) = σ := by
  cases σ with
  | mk F alloc => simp only [LRen.st, hI.facts_rt, nats_rt5 hI.ρπ]

theorem mopP_rt (op : MetaOpP Fm Qm) : R'.mopP (R.mopP op) = op := by
  cases op <;> simp only [LRen.mopP, MetaOpP.ren5, hI.code_rt, hI.F1, ph_rt5 hI.ρπ, phs_rt5 hI.ρπ,
    List.map_map, Function.comp_def, hI.ρπ, List.map_id']

theorem ops_rt : ∀ ops : List (MetaOpP Fm Qm), (ops.map R.mopP).map R'.mopP = ops
  | [] => rfl
  | op :: ops => by simp only [List.map_cons, hI.mopP_rt, ops_rt ops]

end LInv

theorem LRen.res_inadm {L : Logic5 Fm Qm} {π : Nat → Nat} (R : LRen L π) (r : Res Fm Qm) :
    R.res r = .inadmissible ↔ r = .inadmissible := by
  cases r <;> simp [LRen.res]

/-! ## The conjugate allocator -/

/-- **The π-conjugate of `A`** (C-4.12 `conjA`, with the inverse renaming `R'` for ρ = π⁻¹). -/
def conjA5 {L : Logic5 Fm Qm} {ρ : Nat → Nat} (R' : LRen L ρ) (π : Nat → Nat) (A : Alloc5 Fm Qm) :
    Alloc5 Fm Qm where
  inv σ p o args w e := π (A.inv (R'.st σ) p (ρ o) (args.map (AVal.ren ρ)) (wren5 ρ w) (Tg5 ρ e))
  mc σ p ops := (A.mc (R'.st σ) p (ops.map R'.mopP)).map π

namespace LInv
variable {L : Logic5 Fm Qm} {π ρ : Nat → Nat} {R : LRen L π} {R' : LRen L ρ} (hI : LInv R R')
include hI

theorem conjA5_inv (A : Alloc5 Fm Qm) (σ : State Fm Qm) (p o : Nat) (args : List AVal)
    (w : List (Nat × List Val)) (e : Nat × List Val) :
    (conjA5 R' π A).inv (R.st σ) p (π o) (args.map (AVal.ren π)) (wren5 π w) (Tg5 π e) =
      π (A.inv σ p o args w e) := by
  simp only [conjA5, hI.st_rt, hI.ρπ, avals_rt5 hI.ρπ, wren_rt5 hI.ρπ, Tg_rt5 hI.ρπ]

theorem conjA5_mc (A : Alloc5 Fm Qm) (σ : State Fm Qm) (p : Nat) (ops : List (MetaOpP Fm Qm)) :
    (conjA5 R' π A).mc (R.st σ) p (ops.map R.mopP) = (A.mc σ p ops).map π := by
  simp only [conjA5, hI.st_rt, hI.ops_rt]

/-- **`conjA5 R' π A` is a π-conjugate of `A`** (`ThG.Conj5`), unconditionally. -/
theorem conj5 (A : Alloc5 Fm Qm) : R.Conj5 A (conjA5 R' π A) where
  inv σ p o args w c _ e _ := hI.conjA5_inv A σ p o args w e
  mc σ p ops := hI.conjA5_mc A σ p ops

/-- **FS-0's allocator class is closed under conjugation** (C-4.12 `admE_conj`), for any logic
with a pair of inverse renamings, π fixing `Gen`. -/
theorem adm5_conj (hG : ∀ i ∈ genesisIds, π i = i) {A : Alloc5 Fm Qm} (hA : Adm5 L A) :
    Adm5 L (conjA5 R' π A) := by
  have hπ := hI.inj
  refine ⟨fun σ p ops => ?_, fun σ p o args w => ?_⟩
  · obtain ⟨σ₁, rfl⟩ : ∃ σ₁, σ = R.st σ₁ := ⟨R'.st σ, (hI.symm.st_rt σ).symm⟩
    obtain ⟨ops₁, rfl⟩ : ∃ o₁ : List (MetaOpP Fm Qm), ops = o₁.map R.mopP :=
      ⟨ops.map R'.mopP, (hI.symm.ops_rt ops).symm⟩
    rw [hI.conjA5_mc A σ₁ p ops₁, R.admissibleMP_ren hπ hG]
    exact hA.1 σ₁ p ops₁
  · obtain ⟨σ₁, rfl⟩ : ∃ σ₁, σ = R.st σ₁ := ⟨R'.st σ, (hI.symm.st_rt σ).symm⟩
    obtain ⟨o₁, rfl⟩ : ∃ o₁, o = π o₁ := ⟨ρ o, (hI.πρ o).symm⟩
    obtain ⟨a₁, rfl⟩ : ∃ a₁ : List AVal, args = a₁.map (AVal.ren π) :=
      ⟨args.map (AVal.ren ρ), (avals_rt5 hI.πρ args).symm⟩
    obtain ⟨w₁, rfl⟩ : ∃ w₁, w = wren5 π w₁ := ⟨wren5 ρ w, (wren_rt5 hI.πρ w).symm⟩
    rw [R.invoke_ren hπ hG σ₁ p o₁ a₁ w₁ (A.inv σ₁ p o₁ a₁ w₁) _
      (fun c _ e _ => hI.conjA5_inv A σ₁ p o₁ a₁ w₁ e)]
    intro h
    exact hA.2 σ₁ p o₁ a₁ w₁ ((R.res_inadm _).1 h)

end LInv

/-! ## Th-G, observer half, over FS-0's class -/

/-- The frozen run class (FS-14, τ = frozen): every commit is allowed (C-4.12 `allowedCR .frozen`). -/
def frozen5 : Alloc5 Fm Qm → Theta5 → State Fm Qm → Commit5 Fm Qm → Prop := fun _ _ _ _ => True

/-- **Th-G, observer half (raw form), over FS-0's class `Adm5`, generic logic** — no conjugate
allocator hypothesis (C-4.12 `thG_obsE`). Any allowed-commit predicate closed under π for the
conjugate (`hall`; trivial for `frozen5`). -/
theorem thG_obsA5G {S : Spec} {L : Logic5 Fm Qm} {π ρ : Nat → Nat} {R : LRen L π} {R' : LRen L ρ}
    (hI : LInv R R') (hM : R.MetaOK) (hG : ∀ i ∈ genesisIds, π i = i)
    {allowed : Alloc5 Fm Qm → Theta5 → State Fm Qm → Commit5 Fm Qm → Prop}
    {Γ : State Fm Qm} {K : Tmpl5 Fm Qm S} (hK : AccObs5 L (Adm5 L) allowed Γ K)
    {A : Alloc5 Fm Qm} (hA : Adm5 L A)
    (hall : ∀ θ σ κ, allowed A θ σ κ → allowed (conjA5 R' π A) (thetaRen5 π θ) (R.st σ) (R.commit κ))
    (hΓ : R.st Γ = Γ) (hF : KFix5 R K) {θ : Theta5} {σ₀ : State Fm Qm}
    (hIn : instantiate5 L Γ K A = some (θ, σ₀))
    {σ : State Fm Qm} (hσ : KReach5 L A (allowed A θ) σ₀ σ)
    (q : S.Ob) (arg : List Val) (hs : sortsMatch (S.argQ q) arg = true)
    (ha : ∀ i ∈ arg.filterMap Val.ident?, i ∈ σ.alloc) :
    OutEq (S.obs q (K.alpha (thetaRen5 π θ) (R.st σ)) (arg.map (Val.ren π)))
      (SOut.ren π (S.obs q (K.alpha θ σ) arg)) :=
  thG_obs5 R hM hI.inj hG hK hA (hI.adm5_conj hG hA) (hI.conj5 A) hall hΓ hF hIn hσ q arg hs ha

/-- **Th-G, observer half, frozen run class, FS-0's class** (generic logic). -/
theorem thG_obsA5 {S : Spec} {L : Logic5 Fm Qm} {π ρ : Nat → Nat} {R : LRen L π} {R' : LRen L ρ}
    (hI : LInv R R') (hM : R.MetaOK) (hG : ∀ i ∈ genesisIds, π i = i)
    {Γ : State Fm Qm} {K : Tmpl5 Fm Qm S} (hK : AccObs5 L (Adm5 L) frozen5 Γ K)
    {A : Alloc5 Fm Qm} (hA : Adm5 L A)
    (hΓ : R.st Γ = Γ) (hF : KFix5 R K) {θ : Theta5} {σ₀ : State Fm Qm}
    (hIn : instantiate5 L Γ K A = some (θ, σ₀))
    {σ : State Fm Qm} (hσ : KReach5 L A (frozen5 A θ) σ₀ σ)
    (q : S.Ob) (arg : List Val) (hs : sortsMatch (S.argQ q) arg = true)
    (ha : ∀ i ∈ arg.filterMap Val.ident?, i ∈ σ.alloc) :
    OutEq (S.obs q (K.alpha (thetaRen5 π θ) (R.st σ)) (arg.map (Val.ren π)))
      (SOut.ren π (S.obs q (K.alpha θ σ) arg)) :=
  thG_obsA5G hI hM hG hK hA (fun _ _ _ _ => trivial) hΓ hF hIn hσ q arg hs ha

/-! ## L₅/E₅ instance -/

theorem inj_of_linv5 {π ρ : Nat → Nat} (h : ∀ i, ρ (π i) = i) : ∀ a b, π a = π b → a = b :=
  fun a b e => by rw [← h a, ← h b, e]

theorem linvL5E {π ρ : Nat → Nat} (hρπ : ∀ i, ρ (π i) = i) (hπρ : ∀ i, π (ρ i) = i) (H : Str → Str) :
    LInv (renL5E (inj_of_linv5 hρπ) H) (renL5E (inj_of_linv5 hπρ) H) := by
  have e1 : ρ ∘ π = @_root_.id Nat := funext hρπ
  have e2 : π ∘ ρ = @_root_.id Nat := funext hπρ
  refine ⟨hρπ, hπρ, fun φ => ?_, fun φ => ?_, fun q => ?_, fun q => ?_⟩
  · show Formula.ren ρ (Formula.ren π φ) = φ
    rw [Formula.ren_comp5, e1, Formula.ren_id5]
  · show Formula.ren π (Formula.ren ρ φ) = φ
    rw [Formula.ren_comp5, e2, Formula.ren_id5]
  · show Query.ren ρ (Query.ren π q) = q
    rw [Query.ren_comp5, e1, Query.ren_id5]
  · show Query.ren π (Query.ren ρ q) = q
    rw [Query.ren_comp5, e2, Query.ren_id5]

/-- **Th-G, observer half, on L₅ with E₅, every `H`, frozen run class, FS-0's class** (RC-20):
π a permutation (inverse ρ) fixing `Gen`; no hypothesis on allocators. -/
theorem thG_obsA5_L5E {S : Spec} (H : Str → Str) {π ρ : Nat → Nat} (hρπ : ∀ i, ρ (π i) = i)
    (hπρ : ∀ i, π (ρ i) = i) (hG : ∀ i ∈ genesisIds, π i = i)
    {Γ : State Formula Query} {K : Tmpl5 Formula Query S}
    (hK : AccObs5 (L5 H (cost5 H)) (Adm5 (L5 H (cost5 H))) frozen5 Γ K)
    {A : Alloc5 Formula Query} (hA : Adm5 (L5 H (cost5 H)) A)
    (hΓ : (renL5E (inj_of_linv5 hρπ) H).st Γ = Γ) (hF : KFix5 (renL5E (inj_of_linv5 hρπ) H) K)
    {θ : Theta5} {σ₀ : State Formula Query}
    (hIn : instantiate5 (L5 H (cost5 H)) Γ K A = some (θ, σ₀))
    {σ : State Formula Query} (hσ : KReach5 (L5 H (cost5 H)) A (frozen5 A θ) σ₀ σ)
    (q : S.Ob) (arg : List Val) (hs : sortsMatch (S.argQ q) arg = true)
    (ha : ∀ i ∈ arg.filterMap Val.ident?, i ∈ σ.alloc) :
    OutEq (S.obs q (K.alpha (thetaRen5 π θ) ((renL5E (inj_of_linv5 hρπ) H).st σ)) (arg.map (Val.ren π)))
      (SOut.ren π (S.obs q (K.alpha θ σ) arg)) :=
  thG_obsA5 (linvL5E hρπ hπρ H) (metaOK_L5E _ H) hG hK hA hΓ hF hIn hσ q arg hs ha

/-! ## Th-G over domains (Δ6: A4 only on `arg ∈ Dom_q`) -/

/-- FS-14 **A4 over a domain** `D` (Δ6: the observer clause is required only for arguments in the
domain `Dom_q`, given by the observer's domain guard). -/
def A4D_5 {S : Spec} (L : Logic5 Fm Qm) (K : Tmpl5 Fm Qm S) (D : S.Ob → List Val → Prop) (θ : Theta5)
    (reach : State Fm Qm → Prop) : Prop :=
  ∀ σ, reach σ → ∀ q arg, D q arg → sortsMatch (S.argQ q) arg = true →
    (∀ i ∈ arg.filterMap Val.ident?, i ∈ σ.alloc) →
    OutEq ((K.decQ q).runQ (L.evalQ (K.Q θ q) (progS σ.F (K.VK θ)) (obsParams (K.inpQ q arg))))
      (S.obs q (K.alpha θ σ) arg)

def AccObsD5 {S : Spec} (L : Logic5 Fm Qm) (Adm : Alloc5 Fm Qm → Prop)
    (allowed : Alloc5 Fm Qm → Theta5 → State Fm Qm → Commit5 Fm Qm → Prop) (D : S.Ob → List Val → Prop)
    (Γ : State Fm Qm) (K : Tmpl5 Fm Qm S) : Prop :=
  ∀ A, Adm A → ∃ θ σ₀, instantiate5 L Γ K A = some (θ, σ₀) ∧ A4D_5 L K D θ (KReach5 L A (allowed A θ) σ₀)

/-- **Th-G, observer half, over domains, FS-0's class, frozen run class, generic logic**: for a
domain closed under π (NO-2; for a D1 domain guard, `d1_equivariant`), the raw G1b conclusion holds
for every `arg ∈ Dom_q`. -/
theorem thG_obsD5 {S : Spec} {L : Logic5 Fm Qm} {π ρ : Nat → Nat} {R : LRen L π} {R' : LRen L ρ}
    (hI : LInv R R') (hM : R.MetaOK) (hG : ∀ i ∈ genesisIds, π i = i) {D : S.Ob → List Val → Prop}
    (hD : ∀ q arg, D q arg → D q (arg.map (Val.ren π)))
    {Γ : State Fm Qm} {K : Tmpl5 Fm Qm S} (hK : AccObsD5 L (Adm5 L) frozen5 D Γ K)
    {A : Alloc5 Fm Qm} (hA : Adm5 L A)
    (hΓ : R.st Γ = Γ) (hF : KFix5 R K) {θ : Theta5} {σ₀ : State Fm Qm}
    (hIn : instantiate5 L Γ K A = some (θ, σ₀))
    {σ : State Fm Qm} (hσ : KReach5 L A (frozen5 A θ) σ₀ σ)
    (q : S.Ob) (arg : List Val) (hdom : D q arg) (hs : sortsMatch (S.argQ q) arg = true)
    (ha : ∀ i ∈ arg.filterMap Val.ident?, i ∈ σ.alloc) :
    OutEq (S.obs q (K.alpha (thetaRen5 π θ) (R.st σ)) (arg.map (Val.ren π)))
      (SOut.ren π (S.obs q (K.alpha θ σ) arg)) := by
  have hπ := hI.inj
  obtain ⟨θ1, σ1, hI1, hA4⟩ := hK A hA
  rw [hIn] at hI1
  simp only [Option.some.injEq, Prod.mk.injEq] at hI1
  obtain ⟨rfl, rfl⟩ := hI1
  obtain ⟨θ2, σ2, hI2, hB4⟩ := hK _ (hI.adm5_conj hG hA)
  have hrun := R.runScript5_conj hM hπ hG (hI.conj5 A) K.script Γ [] θ σ₀ hF.script hIn
  rw [hΓ] at hrun
  have e2 : instantiate5 L Γ K (conjA5 R' π A) = some (thetaRen5 π θ, R.st σ₀) := hrun
  rw [e2] at hI2
  simp only [Option.some.injEq, Prod.mk.injEq] at hI2
  obtain ⟨rfl, rfl⟩ := hI2
  have hσ' : KReach5 L (conjA5 R' π A) (frozen5 (conjA5 R' π A) (thetaRen5 π θ)) (R.st σ₀) (R.st σ) :=
    R.kreach5_conj hM hπ hG (hI.conj5 A) (fun _ _ _ => trivial) hσ
  have h1 := hA4 σ hσ q arg hdom hs ha
  have h2 := hB4 (R.st σ) hσ' q (arg.map (Val.ren π)) (hD q arg hdom) (by rw [sortsMatch_ren5]; exact hs) (by
    intro i hi
    rw [identsV_ren5] at hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact (List.mem_map.2 ⟨j, ha j hj, rfl⟩ : π j ∈ σ.alloc.map π))
  have hR : L.evalQ (K.Q (thetaRen5 π θ) q) (progS (R.st σ).F (K.VK (thetaRen5 π θ)))
      (obsParams (K.inpQ q (arg.map (Val.ren π)))) =
      renLL π (L.evalQ (K.Q θ q) (progS σ.F (K.VK θ)) (obsParams (K.inpQ q arg))) := by
    have e := R.evalQ (K.Q θ q) _ _ (obsParams (K.inpQ q arg)) (R.progS_ren hπ σ.F (K.VK θ))
    rw [hF.Q θ q] at e
    rw [hF.VK, hF.inpQ, ← obsParams_ren]
    exact e
  rw [hR, Quintessence.C44.ThG.Dec.runQ_ren hπ] at h2
  exact Quintessence.C44.ThG.OutEq.trans (Quintessence.C44.ThG.OutEq.symm h2)
    (Quintessence.C44.ThG.OutEq.ren π h1)

/-- A D1 domain on atom spec arguments: `Dom_q := {arg : in(arg) ⊨ δ_q}` (Δ6). -/
def domD1 {S : Spec} (H : Str → Str) (δ : S.Ob → Formula) : S.Ob → List Val → Prop :=
  fun q arg => inDom H (δ q) (arg.map CVal.atom) = true

/-- NO-2 for `domD1`: a D1 domain is closed under every injective π (`d1_equivariant`). -/
theorem domD1_closed {S : Spec} (H : Str → Str) {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b)
    (δ : S.Ob → Formula) (hδ : ∀ q, isD1 (δ q) = true) :
    ∀ q arg, domD1 H δ q arg → domD1 H δ q (arg.map (Val.ren π)) := by
  intro q arg h
  unfold domD1 at h ⊢
  have e : (arg.map (Val.ren π)).map CVal.atom = (arg.map CVal.atom).map (CVal.ren π) := by
    simp only [List.map_map, Function.comp_def, CVal.ren]
  rw [e, d1_equivariant H hπ (δ q) (hδ q)]
  exact h

/-- **Th-G, observer half, over D1 domains, on L₅ with E₅, every `H`, FS-0's class** (RC-20). -/
theorem thG_obsD5_L5E {S : Spec} (H : Str → Str) {π ρ : Nat → Nat} (hρπ : ∀ i, ρ (π i) = i)
    (hπρ : ∀ i, π (ρ i) = i) (hG : ∀ i ∈ genesisIds, π i = i) (δ : S.Ob → Formula)
    (hδ : ∀ q, isD1 (δ q) = true)
    {Γ : State Formula Query} {K : Tmpl5 Formula Query S}
    (hK : AccObsD5 (L5 H (cost5 H)) (Adm5 (L5 H (cost5 H))) frozen5 (domD1 H δ) Γ K)
    {A : Alloc5 Formula Query} (hA : Adm5 (L5 H (cost5 H)) A)
    (hΓ : (renL5E (inj_of_linv5 hρπ) H).st Γ = Γ) (hF : KFix5 (renL5E (inj_of_linv5 hρπ) H) K)
    {θ : Theta5} {σ₀ : State Formula Query}
    (hIn : instantiate5 (L5 H (cost5 H)) Γ K A = some (θ, σ₀))
    {σ : State Formula Query} (hσ : KReach5 (L5 H (cost5 H)) A (frozen5 A θ) σ₀ σ)
    (q : S.Ob) (arg : List Val) (hdom : domD1 H δ q arg) (hs : sortsMatch (S.argQ q) arg = true)
    (ha : ∀ i ∈ arg.filterMap Val.ident?, i ∈ σ.alloc) :
    OutEq (S.obs q (K.alpha (thetaRen5 π θ) ((renL5E (inj_of_linv5 hρπ) H).st σ)) (arg.map (Val.ren π)))
      (SOut.ren π (S.obs q (K.alpha θ σ) arg)) :=
  thG_obsD5 (linvL5E hρπ hπρ H) (metaOK_L5E _ H) hG (domD1_closed H (inj_of_linv5 hρπ) δ hδ) hK hA hΓ hF hIn hσ
    q arg hdom hs ha

/-! ## The clean G1b form (A1 equivariance) -/

/-- Observers respect `SEq` (C-4.12 `ObsResp`, spec well-formedness). -/
def ObsResp5 (S : Spec) : Prop :=
  ∀ q s t a, SEq s t → S.obs q s a = S.obs q t a ∨ OutEq (S.obs q s a) (S.obs q t a)

/-- A family of logic renamings, one for each injective π (for L₅: `renL5E`). -/
abbrev RenFam (L : Logic5 Fm Qm) := ∀ π : Nat → Nat, (∀ a b, π a = π b → a = b) → LRen L π

/-- **FS-14 A1(iii)** (equivariance of α) at θ, for every permutation π fixing `Alloc(Γ) ∪ Gen`. -/
def A1e5 {S : Spec} {L : Logic5 Fm Qm} (RF : RenFam L) (Γ : State Fm Qm) (K : Tmpl5 Fm Qm S)
    (θ : Theta5) : Prop :=
  ∀ π (hπ : ∀ a b, π a = π b → a = b), (∀ b, ∃ a, π a = b) → (∀ i ∈ Γ.alloc ++ genesisIds, π i = i) →
    ∀ σ, SEq (K.alpha (thetaRen5 π θ) ((RF π hπ).st σ)) (SSt.ren π (K.alpha θ σ))

/-- The part of FS-14's per-template body read by the G1b clean form: instantiation, A1(iii), A4. -/
def AccObsA5 {S : Spec} (L : Logic5 Fm Qm) (RF : RenFam L) (Adm : Alloc5 Fm Qm → Prop)
    (allowed : Alloc5 Fm Qm → Theta5 → State Fm Qm → Commit5 Fm Qm → Prop)
    (Γ : State Fm Qm) (K : Tmpl5 Fm Qm S) : Prop :=
  ∀ A, Adm A → ∃ θ σ₀, instantiate5 L Γ K A = some (θ, σ₀) ∧ A1e5 RF Γ K θ ∧
    A4_5 L K θ (KReach5 L A (allowed A θ) σ₀)

theorem AccObsA5.obs {S : Spec} {L : Logic5 Fm Qm} {RF : RenFam L} {Adm : Alloc5 Fm Qm → Prop}
    {allowed : Alloc5 Fm Qm → Theta5 → State Fm Qm → Commit5 Fm Qm → Prop} {Γ : State Fm Qm}
    {K : Tmpl5 Fm Qm S} (h : AccObsA5 L RF Adm allowed Γ K) : AccObs5 L Adm allowed Γ K := by
  intro A hA
  obtain ⟨θ, σ₀, h1, -, h4⟩ := h A hA
  exact ⟨θ, σ₀, h1, h4⟩

/-- **Th-G, observer half, FS-15 G1b clean form, over FS-0's class, frozen run class, generic
logic** (C-4.12 `thG_obs_cleanE`): `q(π·α(θ, σ), π·arg) ≡ π·q(α(θ, σ), arg)`. -/
theorem thG_obs_cleanA5 {S : Spec} {L : Logic5 Fm Qm} {RF : RenFam L} {π ρ : Nat → Nat}
    (hπ : ∀ a b, π a = π b → a = b) {R' : LRen L ρ} (hI : LInv (RF π hπ) R') (hM : (RF π hπ).MetaOK)
    {Γ : State Fm Qm} {K : Tmpl5 Fm Qm S} (hK : AccObsA5 L RF (Adm5 L) frozen5 Γ K) (hO : ObsResp5 S)
    {A : Alloc5 Fm Qm} (hA : Adm5 L A)
    (hfix : ∀ i ∈ Γ.alloc ++ genesisIds, π i = i) (hΓ : (RF π hπ).st Γ = Γ) (hF : KFix5 (RF π hπ) K)
    {θ : Theta5} {σ₀ : State Fm Qm} (hIn : instantiate5 L Γ K A = some (θ, σ₀))
    {σ : State Fm Qm} (hσ : KReach5 L A (frozen5 A θ) σ₀ σ)
    (q : S.Ob) (arg : List Val) (hs : sortsMatch (S.argQ q) arg = true)
    (ha : ∀ i ∈ arg.filterMap Val.ident?, i ∈ σ.alloc) :
    OutEq (S.obs q (SSt.ren π (K.alpha θ σ)) (arg.map (Val.ren π)))
      (SOut.ren π (S.obs q (K.alpha θ σ) arg)) := by
  have hG : ∀ i ∈ genesisIds, π i = i := fun i hi => hfix i (List.mem_append_right _ hi)
  have h := thG_obsA5 hI hM hG hK.obs hA hΓ hF hIn hσ q arg hs ha
  obtain ⟨θ1, σ1, hI1, hA1, -⟩ := hK A hA
  rw [hIn] at hI1
  simp only [Option.some.injEq, Prod.mk.injEq] at hI1
  obtain ⟨rfl, rfl⟩ := hI1
  have hs' : ∀ b, ∃ a, π a = b := fun b => ⟨ρ b, hI.πρ b⟩
  have he := hA1 π hπ hs' hfix σ
  rcases hO q _ _ (arg.map (Val.ren π)) he.symm with e | e
  · rw [e]; exact h
  · exact Quintessence.C44.ThG.OutEq.trans e h

/-- The L₅/E₅ renaming family. -/
def rfL5E (H : Str → Str) : RenFam (L5 H (cost5 H)) := fun π hπ => renL5E hπ H

/-- **Th-G, G1b clean form, on L₅ with E₅, every `H`, FS-0's class** (RC-20). -/
theorem thG_obs_cleanA5_L5E {S : Spec} (H : Str → Str) {π ρ : Nat → Nat} (hρπ : ∀ i, ρ (π i) = i)
    (hπρ : ∀ i, π (ρ i) = i)
    {Γ : State Formula Query} {K : Tmpl5 Formula Query S}
    (hK : AccObsA5 (L5 H (cost5 H)) (rfL5E H) (Adm5 (L5 H (cost5 H))) frozen5 Γ K) (hO : ObsResp5 S)
    {A : Alloc5 Formula Query} (hA : Adm5 (L5 H (cost5 H)) A)
    (hfix : ∀ i ∈ Γ.alloc ++ genesisIds, π i = i)
    (hΓ : (renL5E (inj_of_linv5 hρπ) H).st Γ = Γ) (hF : KFix5 (renL5E (inj_of_linv5 hρπ) H) K)
    {θ : Theta5} {σ₀ : State Formula Query}
    (hIn : instantiate5 (L5 H (cost5 H)) Γ K A = some (θ, σ₀))
    {σ : State Formula Query} (hσ : KReach5 (L5 H (cost5 H)) A (frozen5 A θ) σ₀ σ)
    (q : S.Ob) (arg : List Val) (hs : sortsMatch (S.argQ q) arg = true)
    (ha : ∀ i ∈ arg.filterMap Val.ident?, i ∈ σ.alloc) :
    OutEq (S.obs q (SSt.ren π (K.alpha θ σ)) (arg.map (Val.ren π)))
      (SOut.ren π (S.obs q (K.alpha θ σ) arg)) :=
  thG_obs_cleanA5 (RF := rfL5E H) (inj_of_linv5 hρπ) (linvL5E hρπ hπρ H) (metaOK_L5E _ H)
    hK hO hA hfix hΓ hF hIn hσ q arg hs ha

/-! ## `Adm5` is non-empty (C-4.12 `Alloc0C`, `admAllocC_A0C`) -/

def bnd5 (l : List Nat) : Nat := l.foldr max 0 + 1

theorem lt_bnd5 : ∀ {l : List Nat} {x : Nat}, x ∈ l → x < bnd5 l
  | [], _, h => by cases h
  | y :: l, x, h => by
    unfold bnd5 at *
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := lt_bnd5 h; unfold bnd5 at this; omega

theorem nodup_map_idxOf5 (b : Nat) {l : List (Nat × List Val)} (hl : l.Nodup) :
    (l.map (fun e => b + l.idxOf e)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ hl
  intro x y hx hy hne heq
  apply hne
  have h1 : l.idxOf x = l.idxOf y := by omega
  rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hx),
    ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)]
  simp only [h1]

/-- Step-6 requests of an invocation (`[]` if `o` names no program). -/
def reqs5 (L : Logic5 Fm Qm) (σ : State Fm Qm) (p o : Nat) (args : List AVal) (w : List (Nat × List Val)) :
    List (Nat × List Val) :=
  match findOp σ.F o with
  | some code => Tof L code p args w σ.F
  | none => []

/-- **`Alloc05`**: fresh Idents above every allocated, live and literal Ident (C-4.12 `Alloc0C`). -/
def Alloc05 (L : Logic5 Fm Qm) : Alloc5 Fm Qm where
  mc σ _ ops := (List.range ((ops.map MetaOpP.nMints).sum)).map (bnd5 (σ.alloc ++ live L σ.F ++ litsP L ops) + ·)
  inv σ p o args w e := bnd5 (σ.alloc ++ live L σ.F ++ litsI o args w) + (reqs5 L σ p o args w).idxOf e

theorem fresh_above5 (l zs : List Nat) (hz : zs.Nodup) (hb : ∀ z ∈ zs, bnd5 l ≤ z) : fresh l zs = true := by
  unfold fresh
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hz, fun z hz' => ?_⟩
  try simp only [decide_eq_true_eq]
  intro hm
  have := lt_bnd5 hm
  have := hb z hz'
  omega

theorem invoke_inadm5 {L : Logic5 Fm Qm} {σ : State Fm Qm} {p o : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} (h : invoke L σ p o args w zf = .inadmissible) :
    ∃ code, findOp σ.F o = some code ∧ admissible L σ (litsI o args w) (zsOf L code p args w zf σ.F) = false := by
  cases hop : findOp σ.F o with
  | none => unfold invoke at h; rw [hop] at h; cases h
  | some code =>
    refine ⟨code, rfl, ?_⟩
    rw [invoke_core L code p o args w zf σ hop] at h
    unfold core9 at h
    revert h
    cases admissible L σ (litsI o args w) (zsOf L code p args w zf σ.F)
    · intro _; rfl
    · intro h
      exfalso
      split at h <;> (try cases h)
      split at h <;> (try cases h)
      split at h <;> (try cases h)
      split at h <;> (try cases h)
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> (try cases h)
      split at h <;> (try cases h)
      split at h <;> cases h

/-- **Non-vacuity of `∀ A, Adm5 L A → …`**: `Alloc05` is in FS-0's class (any logic). -/
theorem adm5_Alloc05 (L : Logic5 Fm Qm) : Adm5 L (Alloc05 L) := by
  refine ⟨fun σ p ops => ?_, fun σ p o args w h => ?_⟩
  · unfold admissibleMP admissible
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fresh_above5 _ _ ?_ ?_, by simp [Alloc05]⟩
    · rw [Alloc05, List.Nodup, List.pairwise_map]
      exact List.nodup_range.imp (fun h1 h2 => h1 (by omega))
    · intro z hz
      simp only [Alloc05, List.mem_map] at hz
      obtain ⟨n, _, rfl⟩ := hz
      omega
  · obtain ⟨code, hop, hadm⟩ := invoke_inadm5 h
    have hT : reqs5 L σ p o args w = Tof L code p args w σ.F := by simp [reqs5, hop]
    have hz : zsOf L code p args w ((Alloc05 L).inv σ p o args w) σ.F =
        (Tof L code p args w σ.F).map (fun e => bnd5 (σ.alloc ++ live L σ.F ++ litsI o args w) +
          (Tof L code p args w σ.F).idxOf e) := by
      simp only [zsOf, Zof, List.map_map, Alloc05, hT]; rfl
    have hnd : (Tof L code p args w σ.F).Nodup := by
      unfold Tof mintReqs; exact nodup_dedup _
    have : admissible L σ (litsI o args w) (zsOf L code p args w ((Alloc05 L).inv σ p o args w) σ.F) = true := by
      unfold admissible
      rw [hz]
      refine fresh_above5 _ _ (nodup_map_idxOf5 _ hnd) (fun z hz' => ?_)
      simp only [List.mem_map] at hz'
      obtain ⟨e, _, rfl⟩ := hz'
      omega
    rw [this] at hadm; cases hadm

/-! ## Non-vacuity of Th-G's hypotheses: `S1` / `K1` -/

/-- `S1`: one unary `Int` relation `0`, no operations, one observer returning the relation as a set. -/
def S1 : Spec where
  Op := Empty
  Ob := Unit
  rels := [0]
  sorts := fun _ => [.int]
  ents := fun _ => []
  inv := []
  init := fun _ => []
  argS := fun o => nomatch o
  argQ := fun _ => []
  prin := fun _ => none
  ops := fun o => nomatch o
  obs := fun _ s _ => .set (s 0)

/-- `R_{h₁}(x) ∨ … ∨ R_{hₙ}(x)` (the false formula `¬(x = x)` for `n = 0`). -/
def atomsOf (l : List Nat) : Formula :=
  l.foldr (fun h φ => .disj (.rel (.pre h) [.var 0]) φ) (.neg (.eq (.var 0) (.var 0)))

def qOf (θ : Theta5) : Query := ⟨[(0, .int)], [.var 0], atomsOf θ.flatten⟩

/-- `K1`: register one unary `Int` relation (its head is minted, `θ = [[h]]`); `V_K = θ`;
observer `{x : R_h(x)}`, decoder `set`; α reads the observer answer (so A4 holds by construction,
and A1 is the logic's renaming invariance). -/
def K1 (H : Str → Str) : Tmpl5 Formula Query S1 where
  script := [fun _ => .mc 1 [.register [[.int]] .frozen]]
  VK := List.flatten
  alpha θ σ := fun r => if r = 0 then evalQ H (qOf θ) (progS σ.F θ.flatten) (obsParams []) else []
  Q θ _ := qOf θ
  inpQ _ _ := []
  decQ _ := .set

theorem atomsOf_ren (π : Nat → Nat) : ∀ l, Formula.ren π (atomsOf l) = atomsOf (l.map π)
  | [] => rfl
  | h :: l => by
    simp only [atomsOf, List.foldr_cons, List.map_cons] at *
    have := atomsOf_ren π l
    unfold atomsOf at this
    simp only [Formula.ren, C43.Ref.ren, Term.ren, List.map_cons, List.map_nil, this]

theorem qOf_ren (π : Nat → Nat) (θ : Theta5) : Query.ren π (qOf θ) = qOf (thetaRen5 π θ) := by
  simp only [qOf, Query.ren, thetaRen5, List.map_cons, List.map_nil, Term.ren, atomsOf_ren,
    List.map_flatten]

theorem flatten_ren5 (π : Nat → Nat) (θ : Theta5) : (thetaRen5 π θ).flatten = θ.flatten.map π := by
  simp only [thetaRen5, List.map_flatten]

/-- π fixes `K1` (every injective π). -/
theorem kfix_K1 (H : Str → Str) {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) : KFix5 (renL5E hπ H) (K1 H) where
  script c hc θ := by
    simp only [K1, List.mem_singleton] at hc
    subst hc
    rfl
  VK θ := flatten_ren5 π θ
  Q θ q := qOf_ren π θ
  inpQ q arg := rfl

theorem setEq_dedup5 (R : List (List Val)) : SetEq (dedup R) R := fun _ => mem_dedup

/-- A4 for `K1` holds on **every** state. -/
theorem a4_K1 (H : Str → Str) (θ : Theta5) (reach : State Formula Query → Prop) :
    A4_5 (L5 H (cost5 H)) (K1 H) θ reach := by
  intro σ _ q arg _ _
  show SetEq (dedup _) _
  simp only [K1, if_pos rfl]
  exact setEq_dedup5 _

/-- A1(iii) for `K1` at every θ (L₅'s renaming invariance of `evalQ`). -/
theorem a1_K1 (H : Str → Str) (Γ : State Formula Query) (θ : Theta5) : A1e5 (rfL5E H) Γ (K1 H) θ := by
  intro π hπ _ _ σ r
  by_cases hr : r = 0
  · subst hr
    have e := (renL5E hπ H).evalQ (qOf θ) _ _ (obsParams []) ((renL5E hπ H).progS_ren hπ σ.F θ.flatten)
    have hrQ : (renL5E hπ H).rQ (qOf θ) = qOf (thetaRen5 π θ) := qOf_ren π θ
    have hP : (obsParams ([] : List AVal)).ren π = obsParams [] := rfl
    have e3 : ∀ q S P, (L5 H (cost5 H)).evalQ q S P = evalQ H q S P := fun _ _ _ => rfl
    rw [hrQ, hP, e3, e3] at e
    simp only [K1, SSt.ren, rfL5E, LRen.st, flatten_ren5, ↓reduceIte]
    rw [e]
    exact SetEq.refl _
  · simp only [K1, SSt.ren, hr, ↓reduceIte, renLL, List.map_nil]
    exact SetEq.refl _

/-- The one meta-commit of `K1`'s script succeeds at genesis for every admissible choice. -/
theorem k1_mc_ok (H : Str → Str) (M : List Nat)
    (hM : admissibleMP (L5 H (cost5 H)) (genesis : State Formula Query)
      [MetaOpP.register [[Srt.int]] Mode.frozen] M = true) :
    ∃ m, M = [m] ∧ metaCommitP (L5 H (cost5 H)) genesis 1 [MetaOpP.register [[Srt.int]] Mode.frozen] M =
      .ok ⟨[Fact.rel m 1 .frozen [.int]], genesisIds ++ [m]⟩ [m] := by
  have hM' := hM
  unfold admissibleMP at hM'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hM'
  obtain ⟨hf, hl⟩ := hM'
  match M, hl with
  | [m], _ =>
    refine ⟨m, rfl, ?_⟩
    have hfr : fresh genesisIds [m] = true := by
      unfold admissible at hf
      unfold fresh at hf ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true,
        List.mem_append] at hf ⊢
      exact ⟨hf.1, fun h => hf.2 (Or.inl (Or.inl h))⟩
    unfold metaCommitP
    rw [hM]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hr : resolveP (L5 H (cost5 H)) [MetaOpP.register (Fm := Formula) (Qm := Query) [[Srt.int]] Mode.frozen] [m] =
        .ok [MetaOp.register [m] [[Srt.int]] Mode.frozen] := rfl
    rw [hr]
    unfold metaCommit
    have ha : admissibleM (genesis : State Formula Query).alloc
        [MetaOp.register (Fm := Formula) (Qm := Query) [m] [[Srt.int]] Mode.frozen] = true := by
      unfold admissibleM; simpa [MetaOp.mints, genesis] using hfr
    dsimp only
    rw [ha]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hap : applyOps (L5 H (cost5 H)) 1 ⟨(genesis : State Formula Query).F, (genesis : State Formula Query).alloc, [], []⟩
        [MetaOp.register [m] [[Srt.int]] Mode.frozen] 0 =
        .ok ⟨[Fact.rel m 1 .frozen [.int]], genesisIds ++ [m], [m], []⟩ := by
      simp only [applyOps, applyOp, genesis, hfr]
      rfl
    rw [hap]
    rfl

/-- **`K1` witnesses `S1` (instantiation, A1(iii), A4) for every allocator of FS-0's class.** -/
theorem accObsA5_K1 (H : Str → Str) :
    AccObsA5 (L5 H (cost5 H)) (rfL5E H) (Adm5 (L5 H (cost5 H))) frozen5 genesis (K1 H) := by
  intro A hA
  obtain ⟨m, hm, hok⟩ := k1_mc_ok H _ (hA.1 genesis 1 [MetaOpP.register [[Srt.int]] Mode.frozen])
  refine ⟨[[m]], ⟨[Fact.rel m 1 .frozen [.int]], genesisIds ++ [m]⟩, ?_, a1_K1 H _ _, a4_K1 H _ _⟩
  show runScript5 _ A genesis [] [fun _ => .mc 1 [.register [[.int]] .frozen]] = _
  simp only [runScript5, runC5, hok]
  rfl

theorem obsResp_S1 : ObsResp5 S1 := by
  intro q s t a h
  exact Or.inr (h 0)

/-- The swap `(a b)`. -/
def swap5 (a b : Nat) (i : Nat) : Nat := if i = a then b else if i = b then a else i

theorem swap5_inv {a b : Nat} (i : Nat) : swap5 a b (swap5 a b i) = i := by
  unfold swap5
  by_cases h1 : i = a
  · subst h1; by_cases h2 : b = i <;> simp [h2]
  · by_cases h2 : i = b
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem swap5_gen : ∀ i ∈ genesisIds ++ genesisIds, swap5 7 5000 i = i := by
  intro i hi
  simp only [genesisIds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  unfold swap5
  rcases hi with h | h <;> rcases h with h | h | h | h | h | h | h <;> subst h <;> rfl

/-- The concrete run of `K1` under `Alloc05`: θ = [[7]] (`Gen` = 0..6), by `rfl`. -/
theorem k1_run : instantiate5 (L5 id (cost5 id)) genesis (K1 id) (Alloc05 (L5 id (cost5 id))) =
    some ([[7]], ⟨[Fact.rel 7 1 .frozen [.int]], genesisIds ++ [7]⟩) := by
  rfl

/-- **Non-vacuity of RC-20's clean Th-G form on L₅/E₅** (C-4.12 `thG_kv_nonvacuousE`): for the
concrete run of `K1` under `Alloc05` (in FS-0's class), π = (7 5000), every hypothesis of
`thG_obs_cleanA5_L5E` is discharged; its conclusion holds for the observer, and π moves the
installed state. -/
theorem thG_nonvacuous5 :
    OutEq (S1.obs () (SSt.ren (swap5 7 5000) ((K1 id).alpha [[7]] ⟨[Fact.rel 7 1 .frozen [.int]], genesisIds ++ [7]⟩)) [])
      (SOut.ren (swap5 7 5000) (S1.obs () ((K1 id).alpha [[7]] ⟨[Fact.rel 7 1 .frozen [.int]], genesisIds ++ [7]⟩) [])) ∧
    (renL5E (π := swap5 7 5000) (inj_of_linv5 swap5_inv) id).st
        (⟨[Fact.rel 7 1 .frozen [.int]], genesisIds ++ [7]⟩ : State Formula Query) ≠
      ⟨[Fact.rel 7 1 .frozen [.int]], genesisIds ++ [7]⟩ := by
  refine ⟨thG_obs_cleanA5_L5E (S := S1) id swap5_inv swap5_inv (accObsA5_K1 id) obsResp_S1
    (adm5_Alloc05 _) (fun i hi => swap5_gen i (by simpa [genesis] using hi)) (by decide)
    (kfix_K1 id _) k1_run .refl () [] rfl (by simp), ?_⟩
  decide

end Quintessence.C5
