import Quintessence.C6.NcStep6

/-!
# C6-K3 (positive half), piece 3: MC-T22(a-nc) — `K_map`'s positive grade under χ = nc on Core6

Status: **Machine-checked.** Spec: `foundations/candidates/C-6.3.md` (draft 3) Δ-K3 (unchanged from
C-6.2; freeze obligation C6-K3), FS-12.9 χ = nc, FS-12.12 "Host run", "Induced S-run", as
encoded in `NcRun6.lean` (`NcEv`, `NcT6`, `ncStep6`, `ncInduced6`, `ncHon6`, `ncSizes6`,
`ncRecords6`, `gradeNc6`), which this file uses unchanged.

* `kRz6`, `KMapNc6` — `K_map`'s nc template: its coop data `KMapT6` and FS-12.12's `rz`, read off
  A2's τ-clause as in C-5 (`KM.kRz5`): an admitted invocation of `τ(put)` (`τ(remove)`) with
  arguments `ā` induces `(put, ā)` (`(remove, ā)`); every other admitted commit (any principal's
  other invocations, every meta-commit) is `stutter`.
* `nc_one`, **`nc_sim`** — the simulation: along **every** host run from σK6 (every commit of every
  principal, any arguments, witnesses, allocator choices and meta-commit batches, and honest
  events that are `S_KV` steps), Core6's coop run of the induced S-run ρ̂ from σK6 is fully
  induced, its steps are `S_KV` steps, its states agree with the host run's on `Map`, its
  `size(α)` sequence is the host run's, and every honest event's record equals the coop record of
  ρ̂ at its induced index t̂ (equal charges: `evCharges6_cong`, piece 2).
* **`kmap_grade_nc6`** — MC-T22(a-nc) on Core6: for every allocator of FS-0's class on
  `L6 H E₆^{64}`, `K_map`'s batch commits to σK6, and `gradeNc6` (FS-12.9, μ = wc, χ = nc, Δ7
  allowance, A6-w, observer `space_H`, `w = w_ρ̂`, `n = min(n^H, n^R)`) holds from σK6 for every
  `c_w ≥ 1` and **every host run** whose honest events are `S_KV` steps, with the coop constant
  `c = 32`. **U-17 is answered positively for `K_map`: χ = nc does not refute its positive grade.**
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C6.Coop

open Quintessence.C43 (Val Srt Str Ref Struct dedup SetEq SELF cellsT cellsV mem_dedup)
open Quintessence.C5
open Quintessence.C5.Coop
open Quintessence.C5.KM (codePut5 codeRemove5 TKV5 gAbs5 argsPut argsRem)
open Quintessence.C45Cost (SStep SArg SRun RefModel StepCharge HCharge wRep wH prefMax argVals zf0 putS remS sv)

/-! ## The nc template -/

/-- FS-12.12's `rz` for `K_map` on Core6. -/
def kRz6 (o1 o2 : Nat) (σ : State Formula6 Query6) : Commit5 Formula6 Query6 → Option SStep
  | .inv _ o args _ =>
    if o = o1 then some ⟨0, args.map (fun a => SArg.val a.atomOr)⟩
    else if o = o2 then some ⟨1, args.map (fun a => SArg.val a.atomOr)⟩ else none
  | .mc .. => none

/-- **`K_map`'s nc template on Core6.** -/
def KMapNc6 (H : Str → Str) (m o1 o2 c : Nat) : NcT6 := ⟨KMapT6 H m o1 o2 c, kRz6 o1 o2⟩

/-- Equal records: equal charges and equal post-state `space_H`. -/
def RecEq (H : Str → Str) (m o1 o2 c : Nat) (σ1 σ2 : State Formula6 Query6) (s : SStep) : Prop :=
  ∀ u, evCharges6 H (KMapT6 H m o1 o2 c) u σ1 s = evCharges6 H (KMapT6 H m o1 o2 c) u σ2 s ∧
    spaceH6 u (KMapT6 H m o1 o2 c).VK (coopStep6 H (KMapT6 H m o1 o2 c) σ1 s).1.F =
      spaceH6 u (KMapT6 H m o1 o2 c).VK (coopStep6 H (KMapT6 H m o1 o2 c) σ2 s).1.F

theorem rec6_cong {H : Str → Str} {m o1 o2 c : Nat} {σ1 σ2 : State Formula6 Query6} {s : SStep}
    (h : RecEq H m o1 o2 c σ1 σ2 s) (u : Nat) (t : Nat × (StepCharge × Nat)) :
    rec6 H (KMapT6 H m o1 o2 c) u ((σ1, s), t) = rec6 H (KMapT6 H m o1 o2 c) u ((σ2, s), t) := by
  unfold rec6
  simp only
  rw [(h u).1, (h u).2]

/-! ## Host events, by shape -/

section Shapes
variable (H : Str → Str) (K : NcT6)

theorem ncStep6_inv_cases (σ : State Formula6 Query6) (p o : Nat) (args : List AVal) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) (M : List Nat) :
    ncStep6 H K σ (.commit (.inv p o args w) zf M) = (σ, none) ∨
      ∃ σ' Z outs, invoke (L6K H) σ p o args w zf = .ok σ' Z outs ∧
        ncStep6 H K σ (.commit (.inv p o args w) zf M) = (σ', K.rz σ (.inv p o args w)) := by
  simp only [ncStep6]
  split
  · next σ' Z outs h => exact Or.inr ⟨σ', Z, outs, h, rfl⟩
  · exact Or.inl rfl

theorem ncStep6_mc_cases (σ : State Formula6 Query6) (p : Nat) (ops : List (MetaOpP Formula6 Query6))
    (zf : Nat × List Val → Nat) (M : List Nat) :
    ncStep6 H K σ (.commit (.mc p ops) zf M) = (σ, none) ∨
      ∃ σ' M', metaCommitP (L6K H) σ p ops M = .ok σ' M' ∧
        ncStep6 H K σ (.commit (.mc p ops) zf M) = (σ', K.rz σ (.mc p ops)) := by
  simp only [ncStep6]
  split
  · next σ' M' h => exact Or.inr ⟨σ', M', h, rfl⟩
  · exact Or.inl rfl

end Shapes

/-! ## Coop events of `S_KV` steps -/

section KV
variable (H : Str → Str) {m o1 o2 c : Nat} {F : List (Fact Formula6 Query6)} (hK : KF6 H m o1 o2 c F)
  (al : List Nat)
include hK

theorem coopStep6_put (k v : Str) :
    coopStep6 H (KMapT6 H m o1 o2 c) ⟨F, al⟩ (putS k v) =
      (⟨FpOf (L6K H) (codePut6 H m) 2 (argsPut k v) [] zf0 F, al ++ []⟩, true) := by
  have h0 : (putS k v).op = 0 := rfl
  unfold coopStep6
  rw [kT_tau, if_pos h0]
  dsimp only
  rw [kT_inp, kT_WK, kT_p,
    show (argVals (putS k v)).map AVal.atom = argsPut k v from rfl, invoke_put6 H 2 zf0 F hK al k v]

theorem coopStep6_rem (k : Str) (hp : ∃ x, [.str k, x] ∈ rows F m) :
    coopStep6 H (KMapT6 H m o1 o2 c) ⟨F, al⟩ (remS k) =
      (⟨FpOf (L6K H) (codeRemove6 H m) 2 (argsRem k) [] zf0 F, al ++ []⟩, true) := by
  have h1 : (remS k).op = 1 := rfl
  have h0 : (remS k).op ≠ 0 := by rw [h1]; decide
  unfold coopStep6
  rw [kT_tau, if_neg h0, if_pos h1]
  dsimp only
  rw [kT_inp, kT_WK, kT_p,
    show (argVals (remS k)).map AVal.atom = argsRem k from rfl, invoke_remove_present6 H 2 zf0 F hK al k hp]

/-- Every `S_KV` step realises an induced step of `K_map`'s coop run on a `KF6` state. -/
theorem coopStep6_KV {s : SStep} (hs : C47Cost.KVStep s) : (coopStep6 H (KMapT6 H m o1 o2 c) ⟨F, al⟩ s).2 = true := by
  cases hs with
  | put k v => rw [coopStep6_put H hK al k v]
  | rem k =>
    by_cases hp : ∃ x, [.str k, x] ∈ rows F m
    · rw [coopStep6_rem H hK al k hp]
    · have h1 : (remS k).op = 1 := rfl
      have h0 : (remS k).op ≠ 0 := by rw [h1]; decide
      unfold coopStep6
      rw [kT_tau, if_neg h0, if_pos h1]
      dsimp only
      rw [kT_inp, kT_WK, kT_p,
        show (argVals (remS k)).map AVal.atom = argsRem k from rfl, invoke_remove_absent6 H 2 zf0 F hK al k hp]
      rfl
  | get k => rfl
  | keys => rfl

end KV

/-! ## One host event -/

section Sim
variable (H : Str → Str) {m o1 o2 c : Nat} (hg : C44.Acc.Gd m o1 o2 c)
  (hr0 : Reachable (L6K H) (σK6 H m o1 o2 c))
include hg hr0

theorem nc_one {σn σc : State Formula6 Query6} (hRn : Steps (L6K H) (σK6 H m o1 o2 c) σn)
    (hRc : Steps (L6K H) (σK6 H m o1 o2 c) σc) (hag : AgreeM m σn.F σc.F) (e : NcEv)
    (he : ∀ s, e = .honest s → C47Cost.KVStep s) :
    Steps (L6K H) (σK6 H m o1 o2 c) (ncStep6 H (KMapNc6 H m o1 o2 c) σn e).1 ∧
    ((ncStep6 H (KMapNc6 H m o1 o2 c) σn e).2 = none →
      AgreeM m (ncStep6 H (KMapNc6 H m o1 o2 c) σn e).1.F σc.F) ∧
    (∀ s, (ncStep6 H (KMapNc6 H m o1 o2 c) σn e).2 = some s →
      C47Cost.KVStep s ∧ (coopStep6 H (KMapT6 H m o1 o2 c) σc s).2 = true ∧
      AgreeM m (ncStep6 H (KMapNc6 H m o1 o2 c) σn e).1.F (coopStep6 H (KMapT6 H m o1 o2 c) σc s).1.F ∧
      (∀ s', e = .honest s' → s' = s ∧ RecEq H m o1 o2 c σn σc s)) := by
  have hIn := kinv6 H hr0 hRn
  have hIc := kinv6 H hr0 hRc
  have h12 : o1 ≠ o2 := hg.2.2.2.2.1
  obtain ⟨Fn, aln⟩ := σn
  obtain ⟨Fc, alc⟩ := σc
  cases e with
  | honest s =>
    have hs := he s rfl
    have hb := coopStep6_KV H hIn.kf aln hs
    have hcong := coopStep6_cong H (al := aln) (bl := alc) hIn.kf hIc.kf hag s
    rw [ncStep6_honest]
    simp only [show (KMapNc6 H m o1 o2 c).toCoopT6 = KMapT6 H m o1 o2 c from rfl, hb, if_true]
    refine ⟨Steps.trans5 hRn (coopStep6_steps H _ _ s), fun h => (by cases h), fun s0 h0 => ?_⟩
    cases h0
    refine ⟨hs, hcong.1 ▸ hb, hcong.2, fun s' hs' => ?_⟩
    cases hs'
    refine ⟨rfl, fun u => ⟨evCharges6_cong H hIn.kf hIc.kf hag s hIn.cnt hIc.cnt u, ?_⟩⟩
    exact spaceH6_cong u m hcong.2
  | commit κ zf M =>
    cases κ with
    | inv p o args w =>
      rcases ncStep6_inv_cases H (KMapNc6 H m o1 o2 c) ⟨Fn, aln⟩ p o args w zf M with hE | ⟨σ', Z, outs, hI, hE⟩
      · rw [hE]
        exact ⟨hRn, fun _ => hag, fun s h => by cases h⟩
      · rw [hE]
        refine ⟨Steps.tail hRn (Step.inv p o args w zf Z outs hI), ?_, ?_⟩
        · intro hrz
          rcases inv_effect6 H hIn.kf hIn.seals h12 hI with ⟨rfl, k, v, rfl, rfl, rfl⟩ |
            ⟨rfl, k, rfl, rfl, hp, rfl⟩ | ⟨n1, n2, hE'⟩
          · simp [KMapNc6, kRz6] at hrz
          · simp [KMapNc6, kRz6, h12.symm] at hrz
          · exact fun t => (hE' t).trans (hag t)
        · intro s hrz
          refine ⟨?_, ?_, ?_, fun s' h => by cases h⟩ <;>
          rcases inv_effect6 H hIn.kf hIn.seals h12 hI with ⟨rfl, k, v, rfl, rfl, rfl⟩ |
            ⟨rfl, k, rfl, rfl, hp, rfl⟩ | ⟨n1, n2, hE'⟩
          all_goals first
            | (have hs : s = putS k v := by
                simp [KMapNc6, kRz6, argsPut, AVal.atomOr, putS, sv] at hrz; exact hrz.symm
               subst hs)
            | (have hs : s = remS k := by
                simp [KMapNc6, kRz6, argsRem, AVal.atomOr, remS, sv, h12.symm] at hrz; exact hrz.symm
               subst hs)
            | (simp [KMapNc6, kRz6, n1, n2] at hrz)
          · exact .put k v
          · exact .rem k
          · rw [coopStep6_put H hIc.kf alc k v]
          · have hp' : ∃ x, [.str k, x] ∈ rows Fc m := by
              obtain ⟨x, hx⟩ := hp; exact ⟨x, (agree_rows hag _).1 hx⟩
            rw [coopStep6_rem H hIc.kf alc k hp']
          · rw [coopStep6_put H hIc.kf alc k v]
            apply agree_of_rows
            intro t
            rw [rows_put6 H p zf hIn.kf.typed, rows_put6 H 2 zf0 hIc.kf.typed, agree_rows hag t]
          · have hp' : ∃ x, [.str k, x] ∈ rows Fc m := by
              obtain ⟨x, hx⟩ := hp; exact ⟨x, (agree_rows hag _).1 hx⟩
            rw [coopStep6_rem H hIc.kf alc k hp']
            apply agree_of_rows
            intro t
            rw [rows_remove6 H p zf hIn.kf.typed, rows_remove6 H 2 zf0 hIc.kf.typed, agree_rows hag t]
    | mc p ops =>
      rcases ncStep6_mc_cases H (KMapNc6 H m o1 o2 c) ⟨Fn, aln⟩ p ops zf M with hE | ⟨σ', M', hM, hE⟩
      · rw [hE]
        exact ⟨hRn, fun _ => hag, fun s h => by cases h⟩
      · rw [hE]
        obtain ⟨_, _, _, hMM, _⟩ := G.metaCommitP_ok hM
        subst hMM
        refine ⟨Steps.tail hRn (Step.mc p ops _ hM), fun _ => ?_, fun s h => by simp [KMapNc6, kRz6] at h⟩
        exact fun t => (meta_user5 hM _ rfl).trans (hag t)

/-- **The simulation** of a host run by Core6's coop run of its induced S-run. -/
theorem nc_sim : ∀ (evs : List NcEv) (σn σc : State Formula6 Query6),
    Steps (L6K H) (σK6 H m o1 o2 c) σn → Steps (L6K H) (σK6 H m o1 o2 c) σc → AgreeM m σn.F σc.F →
    (∀ s, NcEv.honest s ∈ evs → C47Cost.KVStep s) →
    induced6 H (KMapT6 H m o1 o2 c) σc (ncInduced6 H (KMapNc6 H m o1 o2 c) σn evs) =
        ncInduced6 H (KMapNc6 H m o1 o2 c) σn evs ∧
      (∀ s ∈ ncInduced6 H (KMapNc6 H m o1 o2 c) σn evs, C47Cost.KVStep s) ∧
      ncSizes6 H (KMapNc6 H m o1 o2 c) σn evs =
        ((coopStates6 H (KMapT6 H m o1 o2 c) σc (ncInduced6 H (KMapNc6 H m o1 o2 c) σn evs)).zip
          (ncInduced6 H (KMapNc6 H m o1 o2 c) σn evs)).map
          (fun e => (KMapT6 H m o1 o2 c).aSize (coopStep6 H (KMapT6 H m o1 o2 c) e.1 e.2).1) ∧
      ∀ i0, ∀ x ∈ ncHon6 H (KMapNc6 H m o1 o2 c) σn i0 evs, ∃ j σ', x.2.2 = i0 + j ∧
        (ncInduced6 H (KMapNc6 H m o1 o2 c) σn evs)[j]? = some x.2.1 ∧
        (coopStates6 H (KMapT6 H m o1 o2 c) σc (ncInduced6 H (KMapNc6 H m o1 o2 c) σn evs))[j]? = some σ' ∧
        RecEq H m o1 o2 c x.1 σ' x.2.1
  | [], _, _, _, _, _, _ => ⟨rfl, fun _ h => (by cases h), rfl, fun _ _ h => (by cases h)⟩
  | e :: evs, σn, σc, hRn, hRc, hag, hh => by
    have hh' : ∀ s, NcEv.honest s ∈ evs → C47Cost.KVStep s := fun s hs => hh s (List.mem_cons_of_mem _ hs)
    obtain ⟨h1, h2, h3⟩ := nc_one H hg hr0 hRn hRc hag e (fun s hs => hh s (hs ▸ List.mem_cons_self))
    have hI : ncInduced6 H (KMapNc6 H m o1 o2 c) σn (e :: evs) =
        (ncStep6 H (KMapNc6 H m o1 o2 c) σn e).2.toList ++
          ncInduced6 H (KMapNc6 H m o1 o2 c) (ncStep6 H (KMapNc6 H m o1 o2 c) σn e).1 evs := rfl
    have hS : ncSizes6 H (KMapNc6 H m o1 o2 c) σn (e :: evs) =
        (if (ncStep6 H (KMapNc6 H m o1 o2 c) σn e).2.isSome then
          [(KMapNc6 H m o1 o2 c).aSize (ncStep6 H (KMapNc6 H m o1 o2 c) σn e).1] else []) ++
          ncSizes6 H (KMapNc6 H m o1 o2 c) (ncStep6 H (KMapNc6 H m o1 o2 c) σn e).1 evs := rfl
    cases hr2 : (ncStep6 H (KMapNc6 H m o1 o2 c) σn e).2 with
    | none =>
      obtain ⟨ia, ib, ic, id⟩ := nc_sim evs _ σc h1 hRc (h2 hr2) hh'
      rw [hr2] at hI hS
      simp only [Option.toList, List.nil_append] at hI
      simp only [Option.isSome, if_false, List.nil_append] at hS
      rw [hI, hS]
      refine ⟨ia, ib, ic, fun i0 x hx => ?_⟩
      have hx' : x ∈ ncHon6 H (KMapNc6 H m o1 o2 c) (ncStep6 H (KMapNc6 H m o1 o2 c) σn e).1 (i0 + 0) evs := by
        simp only [ncHon6] at hx
        rw [hr2] at hx
        cases e <;> exact hx
      obtain ⟨j, σ', hj, h4, h5, h6⟩ := id (i0 + 0) x hx'
      exact ⟨j, σ', by omega, h4, h5, h6⟩
    | some s =>
      obtain ⟨hKV, hb, hagp, hhon⟩ := h3 s hr2
      have hRc' := Steps.trans5 hRc (coopStep6_steps H (KMapT6 H m o1 o2 c) σc s)
      obtain ⟨ia, ib, ic, id⟩ := nc_sim evs _ _ h1 hRc' hagp hh'
      rw [hr2] at hI hS
      simp only [Option.toList, List.singleton_append] at hI
      simp only [Option.isSome, if_true, List.singleton_append] at hS
      rw [hI, hS]
      refine ⟨?_, ?_, ?_, fun i0 x hx => ?_⟩
      · show (if (coopStep6 H (KMapT6 H m o1 o2 c) σc s).2 then [s] else []) ++ _ = _
        rw [hb, if_pos rfl, ia]; rfl
      · intro s' hs'
        rcases List.mem_cons.1 hs' with rfl | hs'
        · exact hKV
        · exact ib s' hs'
      · show _ :: _ = ((σc :: coopStates6 H (KMapT6 H m o1 o2 c) _ _).zip (s :: _)).map _
        rw [ic, List.zip_cons_cons, List.map_cons]
        congr 1
        show kvSize6 _ m = kvSize6 _ m
        exact kvSize6_cong hagp
      · simp only [ncHon6] at hx
        rw [hr2] at hx
        have hrest : ∀ y ∈ ncHon6 H (KMapNc6 H m o1 o2 c) (ncStep6 H (KMapNc6 H m o1 o2 c) σn e).1 (i0 + 1) evs,
            ∃ j σ', y.2.2 = i0 + j ∧ (s :: ncInduced6 H (KMapNc6 H m o1 o2 c) (ncStep6 H (KMapNc6 H m o1 o2 c) σn e).1 evs)[j]? = some y.2.1 ∧
              (σc :: coopStates6 H (KMapT6 H m o1 o2 c) (coopStep6 H (KMapT6 H m o1 o2 c) σc s).1
                (ncInduced6 H (KMapNc6 H m o1 o2 c) (ncStep6 H (KMapNc6 H m o1 o2 c) σn e).1 evs))[j]? = some σ' ∧
              RecEq H m o1 o2 c y.1 σ' y.2.1 := by
          intro y hy
          obtain ⟨j, σ', hj, h4, h5, h6⟩ := id (i0 + 1) y hy
          exact ⟨j + 1, σ', by omega, by simpa using h4, by simpa using h5, h6⟩
        show ∃ j σ', x.2.2 = i0 + j ∧ (s :: _)[j]? = some x.2.1 ∧
          (coopStates6 H (KMapT6 H m o1 o2 c) σc (s :: _))[j]? = some σ' ∧ RecEq H m o1 o2 c x.1 σ' x.2.1
        simp only [coopStates6]
        cases e with
        | honest s' =>
          simp only [Option.toList, List.length_singleton] at hx
          rcases List.mem_cons.1 hx with rfl | hx
          · obtain ⟨hss, hrec⟩ := hhon s' rfl
            subst hss
            exact ⟨0, σc, by simp, by simp, by simp, hrec⟩
          · exact hrest x hx
        | commit κ zf M =>
          simp only [Option.toList, List.length_singleton] at hx
          exact hrest x hx

end Sim

/-! ## Lengths -/

theorem coopStates6_length (H : Str → Str) (K : CoopT6) : ∀ (σ : State Formula6 Query6) (ρ : SRun),
    (coopStates6 H K σ ρ).length = ρ.length
  | _, [] => rfl
  | σ, s :: ρ => by simp [coopStates6, coopStates6_length H K _ ρ]

theorem prefMax_length : ∀ (a : Nat) (l : List Nat), (prefMax a l).length = l.length
  | _, [] => rfl
  | a, x :: l => by simp [prefMax, prefMax_length _ l]

theorem rh7Exec_length (w : Nat) : ∀ (mm : C45Cost.KVMap) (ρ : SRun), (C47Cost.rh7Exec w mm ρ).length = ρ.length
  | _, [] => rfl
  | mm, s :: ρ => by simp [C47Cost.rh7Exec, rh7Exec_length w _ ρ]

theorem getD_of_some {α : Type} {l : List α} {i : Nat} {a d : α} (h : l[i]? = some a) : l.getD i d = a := by
  rw [List.getD_eq_getElem?_getD, h]; rfl

theorem mem_zip5 {α β γ δ ε : Type} {A : List α} {B : List β} {C : List γ} {D : List δ} {E : List ε}
    {j : Nat} {a : α} {b : β} {c : γ} {d : δ} {e : ε}
    (ha : A[j]? = some a) (hb : B[j]? = some b) (hc : C[j]? = some c) (hd : D[j]? = some d)
    (he : E[j]? = some e) : ((a, b), (c, (d, e))) ∈ (A.zip B).zip (C.zip (D.zip E)) := by
  apply List.mem_of_getElem?
  rw [List.getElem?_zip_eq_some, List.getElem?_zip_eq_some, List.getElem?_zip_eq_some, List.getElem?_zip_eq_some]
  exact ⟨⟨ha, hb⟩, hc, hd, he⟩

/-! ## MC-T22(a-nc) -/

/-- MC-T22(a-coop) on Core6 at a given good allocator choice (the body of `kmap_grade_coop6`). -/
theorem kmap_coop6_at (H : Str → Str) {m o1 o2 c : Nat} (hg : C44.Acc.Gd m o1 o2 c) (cw : Nat) (hcw : 1 ≤ cw)
    (ρ : SRun) (hρ : ∀ s ∈ ρ, C47Cost.KVStep s) :
    gradeCoop6 H C47Cost.RHash7 (KMapT6 H m o1 o2 c) cw C47Cost.cMap (fun _ => 1) ρ = true := by
  rw [KMapT6, gradeCoop6_up (kmapT6_ok H m o1 o2 c)]
  apply gradeCoop5_of_SE (kmapT5_ok H m o1 o2 c) (by decide)
  rw [C412.CostE.gradeCoopSE_eq (C411.Cost.kmapTA_agree hg) (C412.CostE.kmapTA_ktc hg)]
  exact C49.kmap_grade_coopS hg cw hcw ρ hρ

/-- **MC-T22(a-nc) on Core6 (C6-K3, positive half).** For every allocator of FS-0's class on
`L6 H E₆^{64}`, `K_map`'s batch commits to σK6, and FS-12.9's grade under **χ = nc** holds from σK6
for every `c_w ≥ 1` and every host run (every commit of every principal; honest events `S_KV`
steps), with `c = 32`. -/
theorem kmap_grade_nc6 (H : Str → Str) {A : Alloc5 Formula6 Query6} (hA : Adm5 (L6K H) A) :
    ∃ m o1 o2 c, C44.Acc.Gd m o1 o2 c ∧
      metaCommitP (L6K H) genesis C44.Acc.pK (script6 H) (A.mc genesis C44.Acc.pK (script6 H)) =
        .ok (σK6 H m o1 o2 c) [m, o1, o2, c] ∧
      (KMapNc6 H m o1 o2 c).σ₀ = σK6 H m o1 o2 c ∧
      ∀ cw, 1 ≤ cw → ∀ evs : List NcEv, (∀ s, NcEv.honest s ∈ evs → C47Cost.KVStep s) →
        gradeNc6 H C47Cost.RHash7 (KMapNc6 H m o1 o2 c) cw C47Cost.cMap (fun _ => 1) evs = true := by
  obtain ⟨m, o1, o2, c, hg, hI⟩ := instantiate_KMap6 H hA
  have hr0 : Reachable (L6K H) (σK6 H m o1 o2 c) := by
    obtain ⟨_, _, _, hMM, _⟩ := G.metaCommitP_ok hI
    rw [← hMM] at hI
    exact reach_σK6 H hI
  refine ⟨m, o1, o2, c, hg, hI, rfl, fun cw hcw evs hh => ?_⟩
  obtain ⟨hind, hKV, hsz, hhon⟩ := nc_sim H hg hr0 evs (σK6 H m o1 o2 c) (σK6 H m o1 o2 c)
    (Steps.refl _) (Steps.refl _) (fun _ => Iff.rfl) hh
  have hco := kmap_coop6_at H hg cw hcw _ hKV
  simp only [gradeCoop6, Bool.and_eq_true, List.all_eq_true] at hco
  obtain ⟨-, hall⟩ := hco
  unfold gradeNc6 ncRecords6
  rw [List.all_eq_true]
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
  obtain ⟨j, σ', hj, hρj, hsj, hrec⟩ := hhon 0 x hx
  simp only [Nat.zero_add] at hj
  have hσ₀ : (KMapNc6 H m o1 o2 c).σ₀ = σK6 H m o1 o2 c := rfl
  rw [hσ₀, hj]
  generalize hρh : ncInduced6 H (KMapNc6 H m o1 o2 c) (σK6 H m o1 o2 c) evs = ρh at hind hsz hρj hsj hall
  have hjl : j < ρh.length := by
    rcases Nat.lt_or_ge j ρh.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hρj; cases hρj
  apply hall
  unfold coopRecords6 Z6
  simp only [show (KMapT6 H m o1 o2 c).σ₀ = σK6 H m o1 o2 c from rfl, hind]
  rw [show (KMapNc6 H m o1 o2 c).toCoopT6 = KMapT6 H m o1 o2 c from rfl, hsz]
  refine List.mem_map.2 ⟨_, mem_zip5 hsj hρj (List.getElem?_eq_getElem ?_) (List.getElem?_eq_getElem ?_)
    (List.getElem?_eq_getElem ?_), ?_⟩
  · rw [prefMax_length, List.length_map, List.length_zip, coopStates6_length]; omega
  · show j < (C47Cost.rh7Exec _ [] ρh).length
    rw [rh7Exec_length]; exact hjl
  · rw [prefMax_length, List.length_map]
    show j < (C47Cost.rh7Exec _ [] ρh).length
    rw [rh7Exec_length]; exact hjl
  · rw [rec6_cong hrec]
    rw [getD_of_some (List.getElem?_eq_getElem _), getD_of_some (List.getElem?_eq_getElem _),
      getD_of_some (List.getElem?_eq_getElem _)]

end Quintessence.C6.Coop
