import Quintessence.C45.Model
import Quintessence.C43.Checks

/-!
# C-4.7 faithfulness lemmas, FS-0, FS-3, FS-6, FS-7, FS-16.2 (F-018)

Status: **Machine-checked.** One lemma (or vector) per part-A row of
`foundations/candidates/C-4.7.md` §4.0 that carries `MATCH-PENDING-LEMMA` and
names a check on the core rules (rows C-0-LITS, C-0-ADM-META, C-3-REGC, C-6-*,
C-7-*, C-16.2-RESP, C-16.6-NOOBS). Model-C4.5's meta-commit is `metaCommitR5`
(placeholder resolution, then `metaCommit5`); its invocation is Model-C4.3's
`invoke L0`, unchanged.

**A hypothesis the row does not write.** `applyOp_grant_iff` (row C-6-MO7) needs
`g ∉ Alloc_ws`: `applyOp` re-checks that the minted Ident is fresh. This is the
allocator's admissibility (FS-0), which `metaCommit` checks for the whole batch
(`admissibleM`) before any operation runs; it is not an authorisation condition.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C47.Faith

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2

/-! ## FS-0 -/

/-- C-0-LITS: `lits(κ)` of a (repaired) meta-commit is the union of the operations'
literal Idents. -/
theorem litsR_spec (ops : List MetaOpR) (x : Nat) :
    x ∈ litsR ops ↔ ∃ op ∈ ops, x ∈ op.litIdents := List.mem_flatMap

/-- C-0-LITS: "every Ident constant of a code or constraint that is not a slot name"
(slot names stand for placeholders, which are not literals), plus the literal
argument Idents; a base operation's literals are Model-C4.3's. -/
theorem litIdents_spec (code : Code Formula Query) (κ : Formula) (sub : List (Nat × PH)) (g : PH)
    (op : MetaOpP Formula Query) :
    MetaOpR.litIdents (.installOpS code sub) =
      (code.idents L0).filter (fun x => !decide (x ∈ subKeys sub)) ++ subLits sub ∧
    MetaOpR.litIdents (.installGuardS κ sub g) =
      (L0.idents κ).filter (fun x => !decide (x ∈ subKeys sub)) ++ subLits sub ++ g.lits ∧
    MetaOpR.litIdents (.base op) = op.litIdents L0 := ⟨rfl, rfl, rfl⟩

namespace Cex

open Quintessence.C43.Cex in
/-- **C-0-ADM-META vector `n1_meta_literal_R`**: R5's N1 (C43 `Cex.n1_meta_literal`)
re-run on Model-C4.4's `metaCommitR` and Model-C4.5's `metaCommitR5`. With the literal
`8` in `seal(r, 8)`, the choice `M = [8]` is inadmissible (`8 ∈ lits(κ)`); `[9]` gives
`unauthorized(1)`; the placeholder form succeeds for both choices. -/
theorem n1_meta_literal_R :
    metaCommitR ρN 1 [.base (.installOp codeN), .base (.seal (.lit 7) (.lit 8))] [8] = .inadmissible ∧
    metaCommitR ρN 1 [.base (.installOp codeN), .base (.seal (.lit 7) (.lit 8))] [9] = .unauthorized 1 ∧
    metaCommitR ρN 1 [.base (.installOp codeN), .base (.seal (.lit 7) (.ph 0 0))] [8] =
      .ok ⟨ρN.F ++ [.op 8 1 codeN, .seal 7 8], ρN.alloc ++ [8]⟩ [8] ∧
    metaCommitR ρN 1 [.base (.installOp codeN), .base (.seal (.lit 7) (.ph 0 0))] [9] =
      .ok ⟨ρN.F ++ [.op 9 1 codeN, .seal 7 9], ρN.alloc ++ [9]⟩ [9] ∧
    C45.metaCommitR5 ρN 1 [.base (.installOp codeN), .base (.seal (.lit 7) (.lit 8))] [8] = .inadmissible ∧
    C45.metaCommitR5 ρN 1 [.base (.installOp codeN), .base (.seal (.lit 7) (.lit 8))] [9] =
      .unauthorized 1 ∧
    C45.metaCommitR5 ρN 1 [.base (.installOp codeN), .base (.seal (.lit 7) (.ph 0 0))] [8] =
      .ok ⟨ρN.F ++ [.op 8 1 codeN, .seal 7 8], ρN.alloc ++ [8]⟩ [8] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Cex

/-! ## FS-3 `regc` -/

section Regc
variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-- One operation adds to `regc_ws` exactly the Idents an MO1 mints. -/
theorem applyOp_regc {L : Logic Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (h : applyOp L p ws op = some ws') :
    ws'.regc = ws.regc ++ (match op with | .register rs _ _ => rs | _ => []) := by
  cases op <;> simp only [applyOp] at h <;> (repeat' split at h) <;>
    first | (injection h with h; subst h; simp) | cases h

/-- C-3-REGC: "`regc(r)` is the meta-commit containing the MO1 that minted `r`":
after the operations `ops` of a commit (any prefix of it), `h ∈ regc_ws` iff it was
there before or an MO1 among `ops` minted it. From the start of a commit
(`regc_ws = ∅`) this is "an earlier `.register` of this commit minted `h`". -/
theorem regc_spec {L : Logic Fm Qm} {p : Nat} (h : Nat) :
    ∀ (ops : List (MetaOp Fm Qm)) (ws ws' : WS Fm Qm) (i : Nat), applyOps L p ws ops i = .ok ws' →
      (h ∈ ws'.regc ↔ h ∈ ws.regc ∨ ∃ rs sorts mode, MetaOp.register rs sorts mode ∈ ops ∧ h ∈ rs)
  | [], ws, ws', i, hr => by
    simp only [applyOps, Except.ok.injEq] at hr; subst hr; simp
  | op :: ops, ws, ws', i, hr => by
    simp only [applyOps] at hr
    split at hr
    · rename_i ws1 h1
      rw [regc_spec h ops ws1 ws' (i + 1) hr, applyOp_regc h1]
      cases op with
      | register rs sorts mode =>
        simp only [List.mem_append, List.mem_cons]
        constructor
        · rintro ((h0 | h0) | ⟨rs', s', m', hm, hh⟩)
          · exact Or.inl h0
          · exact Or.inr ⟨rs, sorts, mode, Or.inl rfl, h0⟩
          · exact Or.inr ⟨rs', s', m', Or.inr hm, hh⟩
        · rintro (h0 | ⟨rs', s', m', (hm | hm), hh⟩)
          · exact Or.inl (Or.inl h0)
          · cases hm; exact Or.inl (Or.inr hh)
          · exact Or.inr ⟨rs', s', m', hm, hh⟩
      | _ =>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or]
    · cases hr

theorem regc_spec_commit {L : Logic Fm Qm} {p : Nat} {F : List (Fact Fm Qm)} {A : List Nat}
    {ops : List (MetaOp Fm Qm)} {ws : WS Fm Qm} (hr : applyOps L p ⟨F, A, [], []⟩ ops 0 = .ok ws) (h : Nat) :
    h ∈ ws.regc ↔ ∃ rs sorts mode, MetaOp.register rs sorts mode ∈ ops ∧ h ∈ rs := by
  rw [regc_spec h ops _ ws 0 hr]; simp

end Regc

/-! ## FS-6 -/

section Meta
variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-- C-6-MINTS, MO1: "MO1 mints `k`" (`k ≥ 1`): the resolved operation mints its list
`rs`, the written operation `register([sorts₁, …, sorts_k], mode)` mints
`k = |sorts|`, and an authorised MO1 has `|rs| = k ≥ 1`. -/
theorem mints_register {L : Logic Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} (rs : List Nat)
    (sorts : List (List Srt)) (mode : Mode) :
    (MetaOp.register rs sorts mode : MetaOp Fm Qm).mints = rs ∧
    (MetaOpP.register sorts mode : MetaOpP Fm Qm).nMints = sorts.length ∧
    (applyOp L p ws (.register rs sorts mode) = some ws' → rs.length = sorts.length ∧ rs ≠ []) := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  simp only [applyOp] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1.1.2, hc.1.2⟩
  · cases h

/-- C-6-MINTS, MO2: mints one. -/
theorem mints_installOp (o : Nat) (code : Code Fm Qm) :
    (MetaOp.installOp o code).mints = [o] ∧ (MetaOpP.installOp code : MetaOpP Fm Qm).nMints = 1 :=
  ⟨rfl, rfl⟩

/-- C-6-MINTS, MO5: mints one. -/
theorem mints_installGuard (c : Nat) (κ : Fm) (g : Nat) (g' : PH) :
    (MetaOp.installGuard c κ g : MetaOp Fm Qm).mints = [c] ∧
    (MetaOpP.installGuard κ g' : MetaOpP Fm Qm).nMints = 1 := ⟨rfl, rfl⟩

/-- C-6-MINTS, MO7: mints one. -/
theorem mints_grant (g b : Nat) (H : List Nat) (k : Kind) (b0 b1 : Nat) (rev : Bool) (H' : List PH) :
    (MetaOp.grant g b H k b0 b1 rev : MetaOp Fm Qm).mints = [g] ∧
    (MetaOpP.grant b H' k b0 b1 rev : MetaOpP Fm Qm).nMints = 1 := ⟨rfl, rfl⟩

/-- C-6-MINTS: "the others mint none" (MO3, MO4, MO6, MO8, MO9, MO10). -/
theorem mints_other (op : MetaOp Fm Qm)
    (h : (∃ r o, op = .seal r o) ∨ (∃ r o, op = .unseal r o) ∨ (∃ c, op = .removeGuard c) ∨
      (∃ g, op = .revoke g) ∨ (∃ s r, op = .name s r) ∨ (∃ s, op = .unname s)) :
    op.mints = [] := by
  rcases h with ⟨r, o, rfl⟩ | ⟨r, o, rfl⟩ | ⟨c, rfl⟩ | ⟨g, rfl⟩ | ⟨s, r, rfl⟩ | ⟨s, rfl⟩ <;> rfl

theorem nMints_other (op : MetaOpP Fm Qm)
    (h : (∃ r o, op = .seal r o) ∨ (∃ r o, op = .unseal r o) ∨ (∃ c, op = .removeGuard c) ∨
      (∃ g, op = .revoke g) ∨ (∃ s r, op = .name s r) ∨ (∃ s, op = .unname s)) :
    op.nMints = 0 := by
  rcases h with ⟨r, o, rfl⟩ | ⟨r, o, rfl⟩ | ⟨c, rfl⟩ | ⟨g, rfl⟩ | ⟨s, r, rfl⟩ | ⟨s, rfl⟩ <;> rfl

/-- C-6-H1: "Every Ident in `idents(f)` … lies in `live(F_ws) ∪ Gen ∪ minted(op_i)`". -/
theorem H1_iff (L : Logic Fm Qm) (F : List (Fact Fm Qm)) (ids M : List Nat) :
    H1 L F ids M = true ↔ ∀ i ∈ ids, i ∈ live L F ∨ i ∈ M ∨ i ∈ genesisIds := by
  simp [H1, List.all_eq_true]

/-- C-6-H2: "Every element of `H` (MO7), and every head named in code (MO2, MO5), is
registered in `F_ws`". -/
theorem H2_iff (F : List (Fact Fm Qm)) (hs : List Nat) :
    H2 F hs = true ↔ ∀ h ∈ hs, registered F h = true := by
  simp [H2, List.all_eq_true]

/-- C-6-NOOTHER (by `rfl`), Model-C4.4's `metaCommit`: admissibility, the
operations in order, the installation check, and nothing else. -/
theorem metaCommit_spec (L : Logic Fm Qm) (σ : State Fm Qm) (p : Nat) (ops : List (MetaOp Fm Qm)) :
    metaCommit L σ p ops =
      if !admissibleM σ.alloc ops then .inadmissible else
      match applyOps L p ⟨σ.F, σ.alloc, [], []⟩ ops 0 with
      | .error i => .unauthorized i
      | .ok ws => if installFails L p ws ≠ [] then .install (installFails L p ws)
        else .ok ⟨ws.F, ws.alloc⟩ (ops.flatMap MetaOp.mints) := rfl

/-- C-6-NOOTHER (by `rfl`), Model-C4.5's `metaCommit5` (`install(I)` over operation
indices). -/
theorem metaCommit5_spec (L : Logic Fm Qm) (σ : State Fm Qm) (p : Nat) (ops : List (MetaOp Fm Qm)) :
    C45.metaCommit5 L σ p ops =
      if !admissibleM σ.alloc ops then .inadmissible else
      match applyOps L p ⟨σ.F, σ.alloc, [], []⟩ ops 0 with
      | .error i => .unauthorized i
      | .ok ws => if C45.guardIdx (installFails L p ws) 0 ops ≠ [] then
          .install (C45.guardIdx (installFails L p ws) 0 ops)
        else .ok ⟨ws.F, ws.alloc⟩ (ops.flatMap MetaOp.mints) := rfl

/-- C-6-MO7: "`b ≠ p`; `H ≠ ∅`; every `h ∈ H` has `owner(h) = p` and (`mode(h) = owner`
or `h ∈ regc_ws`)", besides H1 and H2; for an admissible (fresh) mint `g`. -/
theorem applyOp_grant_iff {L : Logic Fm Qm} {p : Nat} {ws : WS Fm Qm} {g b : Nat} {H : List Nat}
    {kind : Kind} {b0 b1 : Nat} {rev : Bool} (hg : g ∉ ws.alloc) :
    (applyOp L p ws (.grant g b H kind b0 b1 rev)).isSome = true ↔
      b ≠ p ∧ H ≠ [] ∧
      (∀ h ∈ H, owns ws.F p h = true ∧ (hasMode ws.F h .owner = true ∨ h ∈ ws.regc)) ∧
      H2 ws.F H = true ∧ H1 L ws.F (Fact.idents L (.grant g p b H kind b0 b1 rev)) [g] = true := by
  have hf : fresh ws.alloc [g] = true := by simp [fresh, hg]
  simp only [applyOp, hf, Bool.true_and]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hc
    simp only [Option.isSome_some, true_iff]
    exact ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩
  · rename_i hc
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro ⟨h1, h2, h3, h4, h5⟩
    apply hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩

/-- C-6-MO7: the effect, "Mints `g`. Inserts `GRANT(g, p, b, H, kind, b₀, b₁, rev)`". -/
theorem applyOp_grant_eff {L : Logic Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} {g b : Nat} {H : List Nat}
    {kind : Kind} {b0 b1 : Nat} {rev : Bool} (h : applyOp L p ws (.grant g b H kind b0 b1 rev) = some ws') :
    ws' = { ws with F := ws.F ++ [.grant g p b H kind b0 b1 rev], alloc := ws.alloc ++ [g] } := by
  simp only [applyOp] at h
  split at h
  · cases h; rfl
  · cases h

end Meta

/-! ## FS-7 -/

section Inv
variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

theorem matchSome_iff {α : Type} (o : Option α) (f : α → Bool) :
    (match o with | some a => f a | none => false) = true ↔ ∃ a, o = some a ∧ f a = true := by
  cases o <;> simp

/-- FS-7 step 2's "matches in length and sorts" (by `rfl`): the sort of each value,
in order, is the sort list (so a `⊥` never matches). -/
theorem sortsMatch_spec (ss : List Srt) (vs : List Val) :
    sortsMatch ss vs = decide (vs.map Val.srt? = ss.map some) := rfl

/-- C-7-2: step 2 passes iff "`args` … match[es] `Asig` in length and sorts, and
every `(j, t̄) ∈ w` has `j ∈ {1, …, |Wsig|}` and `t̄` match[es] `Wsig[j]`" (0-based `j`). -/
theorem wellShaped_iff (code : Code Fm Qm) (args : List Val) (w : List (Nat × List Val)) :
    wellShaped code args w = true ↔
      sortsMatch code.Asig args = true ∧
      ∀ e ∈ w, ∃ ss, code.Wsig[e.1]? = some ss ∧ sortsMatch ss e.2 = true := by
  simp only [wellShaped, Bool.and_eq_true, List.all_eq_true]
  apply and_congr Iff.rfl
  apply forall_congr'; intro e; apply imp_congr_right; intro _
  cases code.Wsig[e.1]? <;> simp

/-- C-7-3: "`tooLarge`: `‖w‖ > β₀ + β₁·‖args‖ + β₂·‖F|Rd‖`". -/
theorem tooBig_iff (code : Code Fm Qm) (F : List (Fact Fm Qm)) (args : List Val)
    (w : List (Nat × List Val)) :
    tooBig code F args w = true ↔
      code.β.1 + code.β.2.1 * cellsT 64 args + code.β.2.2 * rdCells F code.Rd < wCells w := by
  simp [tooBig]

/-- C-1.4-ARGS: `‖args‖ := cells₆₄(args)`, "the argument list taken as one tuple",
is the size step 3 uses (row C-7-3). -/
theorem tooBig_spec (code : Code Fm Qm) (F : List (Fact Fm Qm)) (args : List Val)
    (w : List (Nat × List Val)) :
    tooBig code F args w = true ↔
      code.β.1 + code.β.2.1 * (1 + (args.map (cellsV 64)).sum) + code.β.2.2 * rdCells F code.Rd <
        wCells w := tooBig_iff code F args w

theorem ident?_eq (v : Val) (i : Nat) : v.ident? = some i ↔ v = .id i := by
  cases v <;> simp [Val.ident?]

/-- C-7-4: "some Ident occurring in `args` or `w`". -/
theorem argIdents_spec (args : List Val) (w : List (Nat × List Val)) (i : Nat) :
    i ∈ argIdents args w ↔ Val.id i ∈ args ∨ ∃ j t, (j, t) ∈ w ∧ Val.id i ∈ t := by
  simp only [argIdents, List.mem_filterMap, List.mem_append, List.mem_flatMap, ident?_eq]
  constructor
  · rintro ⟨v, hv | ⟨⟨j, t⟩, hw, ht⟩, rfl⟩
    · exact Or.inl hv
    · exact Or.inr ⟨j, t, hw, ht⟩
  · rintro (h | ⟨j, t, hw, ht⟩)
    · exact ⟨_, Or.inl h, rfl⟩
    · exact ⟨_, Or.inr ⟨(j, t), hw, ht⟩, rfl⟩

/-- C-7-5: "`fail(λᵢ)`: the first `i` in list order such that `γᵢ` is false". -/
theorem firstFail_spec (L : Logic Fm Qm) (S : Struct) (P : Params) (l : Str) :
    ∀ G : List (Str × Fm), firstFail L G S P = some l ↔
      ∃ G1 γ G2, G = G1 ++ (l, γ) :: G2 ∧ L.eval γ S P = false ∧ ∀ e ∈ G1, L.eval e.2 S P = true
  | [] => by simp [firstFail]
  | (l', γ') :: G => by
    have ih := firstFail_spec L S P l G
    simp only [firstFail, List.findSome?_cons] at ih ⊢
    by_cases he : L.eval γ' S P = true
    · simp only [he, ite_true]
      rw [ih]
      constructor
      · rintro ⟨G1, γ, G2, rfl, h1, h2⟩
        refine ⟨(l', γ') :: G1, γ, G2, rfl, h1, ?_⟩
        intro e hm
        rcases List.mem_cons.1 hm with rfl | hm
        · exact he
        · exact h2 e hm
      · rintro ⟨G1, γ, G2, hG, h1, h2⟩
        cases G1 with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hG
          obtain ⟨⟨-, rfl⟩, -⟩ := hG
          rw [he] at h1; cases h1
        | cons e1 G1 =>
          simp only [List.cons_append, List.cons.injEq] at hG
          obtain ⟨-, rfl⟩ := hG
          exact ⟨G1, γ, G2, rfl, h1, fun e hm => h2 e (List.mem_cons_of_mem _ hm)⟩
    · have hf : L.eval γ' S P = false := by simpa using he
      simp only [hf, Bool.false_eq_true, ite_false, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨[], γ', G, rfl, hf, by simp⟩
      · rintro ⟨G1, γ, G2, hG, h1, h2⟩
        cases G1 with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hG
          exact hG.1.1
        | cons e1 G1 =>
          simp only [List.cons_append, List.cons.injEq] at hG
          obtain ⟨rfl, -⟩ := hG
          have := h2 _ List.mem_cons_self
          rw [hf] at this; cases this

/-- C-7-5: no label iff every guard holds. -/
theorem firstFail_none (L : Logic Fm Qm) (S : Struct) (P : Params) (G : List (Str × Fm)) :
    firstFail L G S P = none ↔ ∀ e ∈ G, L.eval e.2 S P = true := by
  simp only [firstFail, List.findSome?_eq_none_iff]
  constructor
  · intro h e he
    have := h e he
    by_cases hv : L.eval e.2 S P = true
    · exact hv
    · simp [hv] at this
  · intro h e he
    simp [h e he]

/-- C-7-5: "`S_pre(h) := F|h` for `h ∈ Rd`, every other reference reads `∅`". -/
theorem progS_spec (F : List (Fact Fm Qm)) (Rd : List Nat) (h : Nat) :
    progS F Rd (.pre h) = (if h ∈ Rd then rows F h else []) ∧ progS F Rd (.post h) = [] ∧
    progS F Rd (.ins h) = [] ∧ progS F Rd (.del h) = [] := ⟨rfl, rfl, rfl, rfl⟩

/-- `F|h` (as tuples): the value lists of the user facts with head `h`. -/
theorem rows_spec (F : List (Fact Fm Qm)) (h : Nat) (vs : List Val) :
    vs ∈ rows F h ↔ Fact.user h vs ∈ F := by
  simp only [rows, List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, he⟩
    cases f with
    | user h' vs' =>
      simp only at he
      split at he
      · cases he; subst_vars; exact hf
      · cases he
    | _ => cases he
  · intro hf; exact ⟨_, hf, by simp⟩

/-- C-7-7: "`F′ := (F \ del) ∪ ins`". -/
theorem applyΔ_spec (F del ins : List (Fact Fm Qm)) (f : Fact Fm Qm) :
    f ∈ applyΔ F del ins ↔ (f ∈ F ∧ f ∉ del) ∨ f ∈ ins := by
  simp only [applyΔ, List.mem_append, List.mem_filter, mem_dedup, Bool.or_eq_true, decide_eq_true_eq]
  by_cases hF : f ∈ F <;> by_cases hd : f ∈ del <;> by_cases hi : f ∈ ins <;> simp [hF, hd, hi]

/-- C-7-9: "`fuel_c := b₀ + b₁·δ_c` if `GRANT[g]` is defined, else `0`" (by `rfl`). -/
theorem fuel_spec (F : List (Fact Fm Qm)) (g δ : Nat) :
    fuel F g δ = (match grantOf F g with | some e => e.b0 + e.b1 * δ | none => 0) := rfl

end Inv

/-! ## Labels and responses (C-7-LAB, C-6-RESULT, C-16.2-RESP, C-16.6-NOOBS) -/

/-- C-7-LAB / C-16.6-NOOBS vector: the result constructors, with their payloads.
`install` carries a list of operation indices (`List Nat`); no constructor carries a
commit index. `inadmissible` is not a core label (audit `adm-only`). -/
theorem res_ctors :
    (∀ r : MRes Formula Query, (∃ σ M, r = .ok σ M) ∨ (∃ i, r = .unauthorized i) ∨
      (∃ I, r = .install I) ∨ r = .inadmissible) ∧
    (MRes.install : List Nat → MRes Formula Query) = MRes.install ∧
    (∀ r : Res Formula Query, (∃ σ Z outs, r = .ok σ Z outs) ∨ r = .unknown ∨ r = .malformed ∨
      r = .tooLarge ∨ r = .forged ∨ (∃ l, r = .fail l) ∨ r = .inadmissible ∨ (∃ H, r = .sealed H) ∨
      (∃ I, r = .dead I) ∨ (∃ B V, r = .veto B V)) ∧
    (Res.ok : St → List (Nat × List Val × Nat) → List (List (List Val)) → Res Formula Query) = Res.ok ∧
    (∀ r : C45.MResp, (∃ M, r = .okM M) ∨ (∃ i, r = .unauthorized i) ∨ (∃ I, r = .install I) ∨
      r = .inadmissible) ∧
    (∀ r : C45.Resp, (∃ Z outs, r = .ok Z outs) ∨ r = .unknown ∨ r = .malformed ∨
      r = .tooLarge ∨ r = .forged ∨ (∃ l, r = .fail l) ∨ r = .inadmissible ∨ (∃ H, r = .sealed H) ∨
      (∃ I, r = .dead I) ∨ (∃ B V, r = .veto B V)) := by
  refine ⟨fun r => ?_, rfl, fun r => ?_, rfl, fun r => ?_, fun r => ?_⟩ <;> cases r <;> simp

/-- C-16.2-RESP: on failure the response is the label. -/
theorem respOf_fail (i : Nat) (I : List Nat) :
    C45.respOf (.unauthorized i) = .unauthorized i ∧ C45.respOf (.install I) = .install I ∧
    C45.respOf .inadmissible = .inadmissible := ⟨rfl, rfl, rfl⟩

/-- C-16.2-RESP: "Return `ok(Z, outs)`" (the post-state is not part of the response). -/
theorem respOfI_ok (σ' : St) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val))) :
    C45.respOfI (.ok σ' Z outs) = .ok Z outs := rfl

/-- C-16.2-RESP: an invocation's failure response is its label. -/
theorem respOfI_fail (l : Str) (H I B V : List Nat) :
    C45.respOfI .unknown = .unknown ∧ C45.respOfI .malformed = .malformed ∧
    C45.respOfI .tooLarge = .tooLarge ∧ C45.respOfI .forged = .forged ∧
    C45.respOfI (.fail l) = .fail l ∧ C45.respOfI (.sealed H) = .sealed H ∧
    C45.respOfI (.dead I) = .dead I ∧ C45.respOfI (.veto B V) = .veto B V ∧
    C45.respOfI .inadmissible = .inadmissible := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- C-6-RESULT / C-16.2-RESP: two results that differ only in the post-state have the
same response (the response is a function of the label and `M`, resp. `Z, outs`). -/
theorem resp_no_state (σ1 σ2 : St) (M : List Nat) (Z : List (Nat × List Val × Nat))
    (outs : List (List (List Val))) :
    C45.respOf (.ok σ1 M) = C45.respOf (.ok σ2 M) ∧
    C45.respOfI (.ok σ1 Z outs) = C45.respOfI (.ok σ2 Z outs) := ⟨rfl, rfl⟩

/-! ## C-2.6-REPR: the signature half of `no-repr-in-logic` -/

/-- C-2.6-REPR, "spec (by signature)": a state is `(F, Alloc)` and nothing else; the
parameter tuple is `(args, w, Z, p, inv)`; a local structure maps references to tuple
sets; `invoke` and Model-C4.5's `metaCommitR5` take no image, index or digest argument
(checked by type ascription). The import half of the audit is not a Lean statement. -/
theorem no_repr_fields {Fm Qm : Type} :
    (State.mk : List (Fact Fm Qm) → List Nat → State Fm Qm) = State.mk ∧
    (Params.mk : List Val → List (Nat × List Val) → List (Nat × List Val × Nat) → Val → Option Nat →
      Params) = Params.mk ∧
    (∀ S : Struct, (S : Ref → List (List Val)) = S) ∧
    (invoke L0 : St → Nat → Nat → List Val → List (Nat × List Val) → (Nat × List Val → Nat) →
      Res Formula Query) = invoke L0 ∧
    (C45.metaCommitR5 : St → Nat → List MetaOpR → List Nat → MRes Formula Query) = C45.metaCommitR5 :=
  ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩

end Quintessence.C47.Faith
