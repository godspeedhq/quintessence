import Quintessence.C43.MetaSetext

/-!
# Part A spec lemmas (core rows, FS-0 to FS-10.1)

Status: **Machine-checked.** One lemma (or vector) per part-A row of
`foundations/candidates/C-4.3.md` §4.0 that asks for a spec lemma in the core
(rows C-0-* to C-10.1). The cost rows C-12.7-* are in `Costs.lean`. Names follow
the rows. Each lemma states the clause's defining equation or membership
condition; most are by `rfl` or by unfolding.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C43

/-! ## FS-0 -/

/-- C-0-OBJ. -/
theorem L0_fields :
    L0.eval = eval ∧ L0.cost = cost ∧ L0.evalQ = evalQ ∧
    L0.cvocab = (fun φ => φ.args.isEmpty && φ.mints.isEmpty && φ.wits.isEmpty) ∧
    L0.stateC = Formula.stateC := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- C-0-LITS. -/
theorem litsI_spec {o x : Nat} {args : List Val} {w : List (Nat × List Val)} :
    x ∈ litsI o args w ↔ x = o ∨ x ∈ argIdents args w := List.mem_cons

theorem litsP_spec {Fm Qm : Type} {L : Logic Fm Qm} {ops : List (MetaOpP Fm Qm)} {x : Nat} :
    x ∈ litsP L ops ↔ ∃ op ∈ ops, x ∈ op.litIdents L := List.mem_flatMap

/-- C-0-LITS: a placeholder is never a literal. -/
theorem PH.lits_ph (i j : Nat) : (PH.ph i j).lits = [] := rfl

theorem core9_inadmissible {wsh tb allA : Bool} {ff : Option Str} {fr : Bool} {H I B V : List Nat}
    {F' : List FactL} {alloc : List Nat} {Z : List (Nat × List Val × Nat)} {outs : List (List (List Val))}
    (h : core9 wsh tb allA ff fr H I B V F' alloc Z outs = .inadmissible) :
    wsh = true ∧ tb = false ∧ allA = true ∧ ff = none ∧ fr = false := by
  unfold core9 at h
  cases wsh <;> cases tb <;> cases allA <;> cases ff <;> cases fr <;> simp at h ⊢
  all_goals (repeat' (first | (cases h; done) | split at h))

theorem core9_ok {wsh tb allA : Bool} {ff : Option Str} {fr : Bool} {H I B V : List Nat}
    {F' : List FactL} {alloc : List Nat} {Z Z' : List (Nat × List Val × Nat)} {outs outs' : List (List (List Val))}
    {σ' : StL} (h : core9 wsh tb allA ff fr H I B V F' alloc Z outs = .ok σ' Z' outs') :
    σ' = ⟨F', alloc⟩ ∧ Z' = Z ∧ outs' = outs := by
  unfold core9 at h
  cases wsh <;> cases tb <;> cases allA <;> cases ff <;> cases fr <;> simp at h
  all_goals (repeat' (first | (cases h; done) | split at h))
  all_goals (cases h; exact ⟨rfl, rfl, rfl⟩)

/-- C-0-ADM-INV: `invoke` returns `inadmissible` iff steps 1–5 pass and the choice
is not admissible (FS-0). -/
theorem invoke_inadmissible_iff {σ : State Formula Query} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} :
    invoke L0 σ p o args w zf = .inadmissible ↔
      ∃ code, findOp σ.F o = some code ∧ wellShaped code args w = true ∧
        tooBig code σ.F args w = false ∧ (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true ∧
        firstFail L0 code.G (progS σ.F code.Rd) (P0of p args w) = none ∧
        admissible L0 σ (litsI o args w) (zsOf code p args w zf σ.F) = false := by
  constructor
  · intro h
    cases hop : findOp σ.F o with
    | none => unfold invoke at h; rw [hop] at h; cases h
    | some code =>
      rw [invoke_core code p o args w zf σ hop] at h
      obtain ⟨h2, h3, h4, h5, h6⟩ := core9_inadmissible h
      exact ⟨code, rfl, h2, h3, h4, h5, h6⟩
  · rintro ⟨code, hop, h2, h3, h4, h5, h6⟩
    rw [invoke_core code p o args w zf σ hop]
    simp [core9, h2, h3, h4, h5, h6]

/-- C-0-ALLOC. -/
theorem step_iff {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm] {L : Logic Fm Qm} {σ σ' : State Fm Qm} :
    Step L σ σ' ↔ (∃ p o args w zf Z outs, invoke L σ p o args w zf = .ok σ' Z outs) ∨
      (∃ p opsP M, metaCommitP L σ p opsP M = .ok σ' M) := by
  constructor
  · rintro (⟨p, o, args, w, zf, Z, outs, h⟩ | ⟨p, ops, M, h⟩)
    · exact Or.inl ⟨p, o, args, w, zf, Z, outs, h⟩
    · exact Or.inr ⟨p, ops, M, h⟩
  · rintro (⟨p, o, args, w, zf, Z, outs, h⟩ | ⟨p, ops, M, h⟩)
    · exact .inv p o args w zf Z outs h
    · exact .mc p ops M h

/-- C-0-ALLOC: `ok ⇒ admissible`. -/
theorem step_admissible {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm] {L : Logic Fm Qm}
    {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOpP Fm Qm)} {M M' : List Nat}
    (h : metaCommitP L σ p ops M = .ok σ' M') : admissibleMP L σ ops M = true := by
  obtain ⟨_, _, _, _, h⟩ := metaCommitP_ok h; exact h

/-! ## FS-1 -/

/-- C-1.1-GEN. -/
theorem genesis_spec : genesisIds = [REL, OP, SEAL, GUARD, GRANT, NAME, SELF] ∧ genesisIds.Nodup := by
  decide

/-- C-1.1-META. -/
theorem isMetaHead_iff {h : Nat} : isMetaHead h = true ↔ h ∈ [REL, OP, SEAL, GUARD, GRANT, NAME] := by
  simp only [isMetaHead, decide_eq_true_eq, REL, OP, SEAL, GUARD, GRANT, NAME, List.mem_cons,
    List.mem_nil_iff, or_false]
  omega

/-- C-1.2-BOT. -/
theorem srt?_bot : Val.bot.srt? = none := rfl
theorem srt?_some {v : Val} (h : v ≠ .bot) : v.srt?.isSome = true := by
  cases v <;> simp_all [Val.srt?]

/-- C-1.3-EQ. -/
theorem evalD_eq {D : List Val} {N : Nat} {S : Struct} {P : Params} {a b : Term} {env : Nat → Val}
    {ρ : Nat → List (List Val)} :
    evalD D N S P (.eq a b) env ρ =
      (noBot [evalT P env a, evalT P env b] && decide (evalT P env a = evalT P env b)) := by
  simp [evalD, noBot, Bool.and_assoc]

/-! ## FS-2 -/

/-- C-2.2-TYPE: a user fact is typed iff `REL[h]` is defined and the values match. -/
def typedFact {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm] (F : List (Fact Fm Qm)) :
    Fact Fm Qm → Bool
  | .user h vs => match relOf F h with
    | some (_, _, s) => sortsMatch s vs
    | none => false
  | _ => true

theorem typedFact_iff {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm] {F : List (Fact Fm Qm)}
    {h : Nat} {vs : List Val} :
    typedFact F (.user h vs) = true ↔ ∃ q m s, relOf F h = some (q, m, s) ∧ sortsMatch s vs = true := by
  unfold typedFact
  cases hr : relOf F h with
  | none => simp [hr]
  | some e =>
    obtain ⟨q, m, s⟩ := e
    simp only [hr]
    exact ⟨fun hs => ⟨q, m, s, rfl, hs⟩, fun ⟨_, _, _, he, hs⟩ => by cases he; exact hs⟩

/-- C-2.2-TYPE / MC-T1(b) in the `typedFact` form. -/
theorem inv_typedFact {σ : State Formula Query} (h : Reachable L0 σ) :
    ∀ f ∈ σ.F, typedFact σ.F f = true := by
  intro f hf
  cases f with
  | user hd vs => obtain ⟨q, m, s, h1, h2⟩ := inv_type' h hd vs hf; exact typedFact_iff.2 ⟨q, m, s, h1, h2⟩
  | _ => rfl

section Idents
variable {Fm Qm : Type} (L : Logic Fm Qm)
/-- C-2.3-IDENTS, one equation per fact form. -/
theorem idents_user (h : Nat) (vs : List Val) :
    Fact.idents L (.user h vs : Fact Fm Qm) = h :: vs.filterMap Val.ident? := rfl
theorem idents_rel (r p : Nat) (m : Mode) (s : List Srt) :
    Fact.idents L (.rel r p m s : Fact Fm Qm) = [REL, r] := rfl
theorem idents_op (o p : Nat) (c : Code Fm Qm) : Fact.idents L (.op o p c) = OP :: o :: c.idents L := rfl
theorem idents_seal (r o : Nat) : Fact.idents L (.seal r o : Fact Fm Qm) = [SEAL, r, o] := rfl
theorem idents_guard (c p g : Nat) (κ : Fm) :
    Fact.idents L (.guard c p g κ : Fact Fm Qm) = GUARD :: c :: g :: L.idents κ := rfl
theorem idents_grant (g a b : Nat) (H : List Nat) (k : Kind) (b0 b1 : Nat) (rev : Bool) :
    Fact.idents L (.grant g a b H k b0 b1 rev : Fact Fm Qm) = GRANT :: g :: H := rfl
theorem idents_name (p : Nat) (s : Str) (r : Nat) : Fact.idents L (.name p s r : Fact Fm Qm) = [NAME, r] := rfl
end Idents

section Der
variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-- C-2.4-DER. -/
theorem owns_unreg {F : List (Fact Fm Qm)} {h : Nat} (hr : relOf F h = none) (p : Nat) (m : Mode) :
    owns F p h = false ∧ hasMode F h m = false := by
  simp [owns, hasMode, hr]

/-- C-2.5-OBJ: `Obj(F) := Gen ∪ {subjects of facts in F}`. -/
def Obj (F : List (Fact Fm Qm)) : List Nat := genesisIds ++ F.filterMap Fact.subj

theorem mem_Obj {F : List (Fact Fm Qm)} {i : Nat} :
    i ∈ Obj F ↔ i ∈ genesisIds ∨ ∃ f ∈ F, f.subj = some i := by
  simp [Obj, List.mem_filterMap]

/-- C-2.4-READ (MO5 one-guard test). -/
theorem guardUnder_iff {F : List (Fact Fm Qm)} {g : Nat} :
    guardUnder F g = true ↔ ∃ c q κ, Fact.guard c q g κ ∈ F := by
  unfold guardUnder; rw [List.any_eq_true]
  constructor
  · rintro ⟨f, hf, he⟩
    cases f with
    | guard c q g' κ => simp only [decide_eq_true_eq] at he; subst he; exact ⟨c, q, κ, hf⟩
    | _ => simp at he
  · rintro ⟨c, q, κ, hf⟩; exact ⟨_, hf, by simp⟩

end Der

/-! ## FS-4 -/

/-- C-4.2-REFS. -/
theorem scope_spec (κ : Formula) : scope L0 κ = κ.refs.map Ref.head := rfl

/-- C-4.3-UZ. -/
theorem mintLookup_spec (P : Params) (j : Nat) (t : List Val) :
    mintLookup P j t = match P.minted.find? (fun e => decide (e.1 = j) && decide (e.2.1 = t)) with
      | some e => .id e.2.2
      | none => .bot := rfl

theorem mintLookup_some {P : Params} {j : Nat} {t : List Val} {z : Nat}
    (h : mintLookup P j t = .id z) : (j, t, z) ∈ P.minted := by
  unfold mintLookup at h
  split at h
  · rename_i e he
    cases h
    have h1 := List.find?_some he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨e1, e2, e3⟩ := e
    simp only at h1; obtain ⟨rfl, rfl⟩ := h1
    exact List.mem_of_find?_eq_some he
  · cases h

/-- C-4.3-INVK. -/
theorem evalD_invk {D : List Val} {N : Nat} {S : Struct} {P : Params} {o : Nat} {env : Nat → Val}
    {ρ : Nat → List (List Val)} :
    (evalD D N S P (.invk o) env ρ = true ↔ P.invoked = some o) ∧
    (evalD D N S P .invkBot env ρ = true ↔ P.invoked = none) := by
  simp [evalD]

/-- C-4.3-QUANT. -/
theorem evalD_ex {D : List Val} {N : Nat} {S : Struct} {P : Params} {x : Nat} {s : Srt} {φ : Formula}
    {env : Nat → Val} {ρ : Nat → List (List Val)} :
    evalD D N S P (.ex x s φ) env ρ = (domS D N s).any (fun v => evalD D N S P φ (setE env x v) ρ) := rfl
theorem evalD_all {D : List Val} {N : Nat} {S : Struct} {P : Params} {x : Nat} {s : Srt} {φ : Formula}
    {env : Nat → Val} {ρ : Nat → List (List Val)} :
    evalD D N S P (.all x s φ) env ρ = (domS D N s).all (fun v => evalD D N S P φ (setE env x v) ρ) := rfl

/-- C-4.3-CNT. -/
theorem evalD_count {D : List Val} {N : Nat} {S : Struct} {P : Params} {t : Term} {xs : List (Nat × Srt)}
    {φ : Formula} {env : Nat → Val} {ρ : Nat → List (List Val)} :
    evalD D N S P (.count t xs φ) env ρ =
      decide (evalT P env t = .num ((tuples D N (xs.map Prod.snd)).countP
        (fun a => evalD D N S P φ (bindL env (xs.map Prod.fst) a) ρ))) := rfl

/-- C-4.3-SUM. -/
theorem evalD_sum {D : List Val} {N : Nat} {S : Struct} {P : Params} {t u : Term} {xs : List (Nat × Srt)}
    {φ : Formula} {env : Nat → Val} {ρ : Nat → List (List Val)} :
    evalD D N S P (.sum t xs u φ) env ρ =
      decide (evalT P env t = .int (sumI ((tuples D N (xs.map Prod.snd)).map
        (fun a => if evalD D N S P φ (bindL env (xs.map Prod.fst) a) ρ
          then (evalT P (bindL env (xs.map Prod.fst) a) u).toInt else 0)))) := rfl

/-- C-4.3-TC (the evaluator's clause; the path characterisation is not proved here). -/
theorem evalD_tc {D : List Val} {N : Nat} {S : Struct} {P : Params} {xs ys : List (Nat × Srt)}
    {φ : Formula} {ss ts : List Term} {env : Nat → Val} {ρ : Nat → List (List Val)} :
    evalD D N S P (.tc xs ys φ ss ts) env ρ =
      atomIn (ts.map (evalT P env)) (tcReach (tuples D N (xs.map Prod.snd))
        (fun a b => evalD D N S P φ (bindL (bindL env (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ)
        (ss.map (evalT P env))) := rfl

/-- C-4.3-QSEM. -/
theorem mem_evalQ {q : Query} {S : Struct} {P : Params} {t : List Val} :
    t ∈ evalQ q S P ↔ ∃ a ∈ tuples (dom q.φ q.out S P) (numBound (dom q.φ q.out S P) q.φ) (q.xs.map Prod.snd),
      evalD (dom q.φ q.out S P) (numBound (dom q.φ q.out S P) q.φ) S P q.φ
        (bindL env0 (q.xs.map Prod.fst) a) ρ0 = true ∧
      t = q.out.map (evalT P (bindL env0 (q.xs.map Prod.fst) a)) ∧ noBot t = true := by
  simp only [evalQ, List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨a, ⟨ha, he⟩, rfl⟩, hn⟩; exact ⟨a, ha, he, rfl, hn⟩
  · rintro ⟨a, ha, he, rfl, hn⟩; exact ⟨⟨a, ⟨ha, he⟩, rfl⟩, hn⟩

/-! ## FS-6 -/

/-- C-6-PH: `metaCommitP_eq`. -/
theorem metaCommitP_eq {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm] {L : Logic Fm Qm}
    {σ : State Fm Qm} {p : Nat} {ops : List (MetaOpP Fm Qm)} {M : List Nat}
    (h : admissibleMP L σ ops M = true) :
    metaCommitP L σ p ops M = match resolveP ops M with
      | .error i => .unauthorized i
      | .ok ops' => metaCommit L σ p ops' := by
  cases hr : resolveP ops M <;> simp [metaCommitP, h, hr]

/-- C-6-PH: `resolveP_spec` (one step of the left-to-right resolution). -/
theorem resolveP_spec {Fm Qm : Type} (op : MetaOpP Fm Qm) (ops : List (MetaOpP Fm Qm))
    (prev : List (List Nat)) (i : Nat) (M : List Nat) :
    resolveGo prev i (op :: ops) M = match resolveOne prev (M.take op.nMints) op with
      | none => .error i
      | some op' => match resolveGo (prev ++ [M.take op.nMints]) (i + 1) ops (M.drop op.nMints) with
        | .ok l => .ok (op' :: l)
        | .error k => .error k := rfl

theorem PH.res_ph {prev : List (List Nat)} {i j : Nat} :
    (PH.ph i j).res prev = (prev[i]?).bind (fun l => l[j]?) := rfl

/-- C-6-WS: `applyOps` is the left fold of `applyOp`; the error index is the first
failing operation. -/
theorem applyOps_spec {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm] {L : Logic Fm Qm} {p : Nat}
    (ws : WS Fm Qm) (op : MetaOp Fm Qm) (ops : List (MetaOp Fm Qm)) (i : Nat) :
    applyOps L p ws (op :: ops) i = match applyOp L p ws op with
      | some ws' => applyOps L p ws' ops (i + 1)
      | none => .error i := rfl

/-- C-6-IC. -/
theorem installFails_spec {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm] {L : Logic Fm Qm} {p : Nat}
    {ws : WS Fm Qm} {c : Nat} :
    c ∈ installFails L p ws ↔ ∃ g κ, (c, g, κ) ∈ ws.newGuards ∧ Fact.guard c p g κ ∈ ws.F ∧
      L.eval κ (idS ws.F) (metaParams p) = false := by
  unfold installFails
  rw [mem_dedup]
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨c', g, κ⟩, ⟨hm, h1, h2⟩, rfl⟩; exact ⟨g, κ, hm, h1, h2⟩
  · rintro ⟨g, κ, hm, h1, h2⟩; exact ⟨⟨c, g, κ⟩, ⟨hm, h1, h2⟩, rfl⟩

/-- C-6-MO5: `guardAuth_iff`. -/
theorem guardAuth_iff {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm] {L : Logic Fm Qm} {p : Nat}
    {ws : WS Fm Qm} {code : Fm} {g : Nat} :
    guardAuth L p ws code g = true ↔
      L.cvocab code = true ∧ scope L code ≠ [] ∧ (∀ h ∈ scope L code, isMetaHead h = false) ∧
      ((g = SELF ∧ ∀ h ∈ scope L code, owns ws.F p h = true ∧
          (hasMode ws.F h .owner = true ∨ h ∈ ws.regc)) ∨
       (g ≠ SELF ∧ ∃ e, grantOf ws.F g = some e ∧ e.b = p ∧ (∀ h ∈ scope L code, h ∈ e.H) ∧
          (e.kind = .state → L.stateC code = true) ∧ guardUnder ws.F g = false)) := by
  constructor
  · exact guardAuth_spec
  · rintro ⟨h1, h2, h3, h4⟩
    unfold guardAuth
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true]
    refine ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩
    rcases h4 with ⟨hs, ho⟩ | ⟨hs, e, he, hb, hH, hk, hu⟩
    · exact Or.inl ⟨hs, fun h hh => ⟨(ho h hh).1, by simpa using (ho h hh).2⟩⟩
    · refine Or.inr ⟨⟨hs, ?_⟩, by simpa using hu⟩
      rw [he]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      refine ⟨⟨hb, hH⟩, ?_⟩
      cases hkd : e.kind
      · exact Or.inr (hk hkd)
      · exact Or.inl (by simp)

/-- C-6-MO6: `removeAuth_iff`. -/
theorem removeAuth_iff {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm] {L : Logic Fm Qm} {p q g : Nat}
    {F : List (Fact Fm Qm)} {κ : Fm} :
    removeAuth L p F q g κ = true ↔
      (p = q ∧ (g ≠ SELF ∨ ∀ h ∈ scope L κ, hasMode F h .frozen = false)) ∨
      (g ≠ SELF ∧ ∃ e, grantOf F g = some e ∧ e.rev = true ∧ ∃ h ∈ scope L κ, h ∈ e.H ∧ owns F p h = true) := by
  unfold removeAuth
  cases hg : grantOf F g with
  | none => simp
  | some e =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true, Option.some.injEq, exists_eq_left']

/-- C-6-MO8: `applyOp_revoke_iff`. -/
theorem applyOp_revoke_iff {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm] {L : Logic Fm Qm} {p g : Nat}
    {ws ws' : WS Fm Qm} :
    applyOp L p ws (.revoke g) = some ws' ↔
      (∃ e, grantOf ws.F g = some e ∧ e.a = p ∧ e.rev = true) ∧
      ws' = { ws with F := ws.F.filter (fun f => match f with
        | .grant g' .. => !decide (g' = g)
        | .guard _ _ g' _ => !decide (g' = g)
        | _ => true) } := by
  simp only [applyOp]
  cases hg : grantOf ws.F g with
  | none => simp
  | some e =>
    dsimp only
    by_cases h : e.a = p ∧ e.rev = true
    · have hc : (decide (e.a = p) && e.rev) = true := by simp [h.1, h.2]
      rw [if_pos hc]
      constructor
      · intro hh; cases hh; exact ⟨⟨e, rfl, h.1, h.2⟩, rfl⟩
      · rintro ⟨_, rfl⟩; rfl
    · have hc : ¬ (decide (e.a = p) && e.rev) = true := by simpa using h
      rw [if_neg hc]
      constructor
      · intro hh; cases hh
      · rintro ⟨⟨e', he', h1, h2⟩, _⟩; cases he'; exact absurd ⟨h1, h2⟩ h

/-- C-7-1. -/
theorem invoke_unknown {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm] {L : Logic Fm Qm}
    {σ : State Fm Qm} {p o : Nat} {args : List Val} {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    (h : findOp σ.F o = none) : invoke L σ p o args w zf = .unknown := by
  unfold invoke; rw [h]

/-- C-7-6: `mintReqs_spec`. -/
theorem mintReqs_spec {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm] {L : Logic Fm Qm} {N : List Qm}
    {S : Struct} {P : Params} {j : Nat} {t : List Val} :
    (j, t) ∈ mintReqs L N S P ↔ ∃ q, N[j]? = some q ∧ t ∈ L.evalQ q S P := by
  unfold mintReqs
  rw [mem_dedup, List.mem_flatten]
  constructor
  · rintro ⟨l, hl, ht⟩
    obtain ⟨⟨q, k⟩, hk, rfl⟩ := List.mem_map.1 hl
    obtain ⟨t', ht', he⟩ := List.mem_map.1 ht
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    rw [List.mem_zipIdx_iff_getElem?] at hk
    exact ⟨q, by simpa using hk, ht'⟩
  · rintro ⟨q, hq, ht⟩
    refine ⟨_, List.mem_map.2 ⟨(q, j), ?_, rfl⟩, List.mem_map.2 ⟨t, ht, rfl⟩⟩
    rw [List.mem_zipIdx_iff_getElem?]; simpa using hq

/-- C-7-10: `invoke_outs`. -/
theorem invoke_outs {σ σ' : StL} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)} {outs : List (List (List Val))}
    {code : Code Formula Query} (hop : findOp σ.F o = some code)
    (h : invoke L0 σ p o args w zf = .ok σ' Z outs) :
    outs = code.Out.map (fun q => evalQ q (progS (FpOf code p args w zf σ.F) code.Rd)
      (P1of code p args w zf σ.F)) ∧
    σ' = ⟨FpOf code p args w zf σ.F, σ.alloc ++ zsOf code p args w zf σ.F⟩ := by
  rw [invoke_core code p o args w zf σ hop] at h
  obtain ⟨h1, _, h3⟩ := core9_ok h
  exact ⟨h3, h1⟩

/-! ## FS-9.2 -/

/-- C-9.2-DEF: `mem_depOf`. -/
theorem mem_depOf {code : Code Formula Query} {F : List FactL} {h : Nat} :
    h ∈ depOf code F ↔ h ∈ code.Rd ∨
      ∃ c q g κ, Fact.guard c q g κ ∈ F ∧ meetsW code.W κ = true ∧ h ∈ scope L0 κ := by
  unfold depOf
  rw [List.mem_append, List.mem_flatMap]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨f, hf, hh⟩
    cases f with
    | guard c q g κ =>
      simp only at hh; split at hh
      · rename_i hw; exact ⟨c, q, g, κ, hf, hw, hh⟩
      · cases hh
    | _ => simp at hh
  · rintro ⟨c, q, g, κ, hf, hw, hh⟩
    exact ⟨_, hf, by simp [hw, hh]⟩

theorem meetsW_iff {W : List Nat} {κ : Formula} : meetsW W κ = true ↔ ∃ h ∈ scope L0 κ, h ∈ W := by
  simp [meetsW]

/-- C-9.2-HYP: `DepHyp`'s fields are FS-9.2 (a)–(g) (by construction; see
`Dependence.lean`). (g) is "admissible at σ₁ iff at σ₂, and at both". -/
theorem depHyp_g {σ1 σ2 : StL} {p o : Nat} {code : Code Formula Query} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} (H : DepHyp σ1 σ2 p o code args w zf) :
    admissible L0 σ1 (litsI o args w) (zsOf code p args w zf σ1.F) = true ∧
    admissible L0 σ2 (litsI o args w) (zsOf code p args w zf σ2.F) = true := H.hg.2

/-! ## FS-10.1 -/

/-- C-10.1: `C_K := {c : GUARD(c, q, g, κ) ∈ F, scope(κ) ∩ V_K ≠ ∅}` and
`P_K := {o : OP(o, p, code) ∈ F, W(code) ∩ V_K ≠ ∅}` (`G_K` is `GK`). -/
def CK (F : List FactL) (VK : List Nat) : List Nat :=
  dedup (F.filterMap fun f => match f with
    | .guard c _ _ κ => if (scope L0 κ).any (fun h => decide (h ∈ VK)) then some c else none
    | _ => none)

def PK (F : List FactL) (VK : List Nat) : List Nat :=
  dedup (F.filterMap fun f => match f with
    | .op o _ code => if code.W.any (fun h => decide (h ∈ VK)) then some o else none
    | _ => none)

theorem mem_CK {F : List FactL} {VK : List Nat} {c : Nat} :
    c ∈ CK F VK ↔ ∃ q g κ, Fact.guard c q g κ ∈ F ∧ ∃ h ∈ scope L0 κ, h ∈ VK := by
  unfold CK; rw [mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, he⟩
    cases f with
    | guard c' q g κ =>
      simp only at he; split at he
      · rename_i hc; cases he; simp only [List.any_eq_true, decide_eq_true_eq] at hc
        exact ⟨q, g, κ, hf, hc⟩
      · cases he
    | _ => simp at he
  · rintro ⟨q, g, κ, hf, hc⟩
    have : (scope L0 κ).any (fun h => decide (h ∈ VK)) = true := by simpa using hc
    exact ⟨_, hf, by dsimp only; rw [if_pos this]⟩

theorem mem_PK {F : List FactL} {VK : List Nat} {o : Nat} :
    o ∈ PK F VK ↔ ∃ p code, Fact.op o p code ∈ F ∧ ∃ h ∈ code.W, h ∈ VK := by
  unfold PK; rw [mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, he⟩
    cases f with
    | op o' p code =>
      simp only at he; split at he
      · rename_i hc; cases he; simp only [List.any_eq_true, decide_eq_true_eq] at hc
        exact ⟨p, code, hf, hc⟩
      · cases he
    | _ => simp at he
  · rintro ⟨p, code, hf, hc⟩
    have : code.W.any (fun h => decide (h ∈ VK)) = true := by simpa using hc
    exact ⟨_, hf, by dsimp only; rw [if_pos this]⟩

/-! ## Further row lemmas (C-4.3-RDOM, -IFP; C-5.2-1; C-6-MO1..MO4, MO9, MO10; C-7-7S, C-7-8) -/

/-- C-4.3-RDOM. -/
theorem mem_dom {φ : Formula} {ts : List Term} {S : Struct} {P : Params} {v : Val} :
    v ∈ dom φ ts S P ↔ domOK v = true ∧ (v ∈ headVals φ.refs S ∨ v ∈ φ.consts ++ Terms.consts ts ∨
      v ∈ mvals (φ.args ++ Terms.args ts) (φ.mints ++ Terms.mints ts) φ.wits
        (φ.usesPrin || Terms.usesPrin ts) φ.usesInvk P) := by
  simp only [dom, mem_dedup, List.mem_filter, List.mem_append, or_assoc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩; exact ⟨h1, h2⟩

theorem domOK_bot : domOK .bot = false := rfl
theorem domOK_num (n : Nat) : domOK (.num n) = false := rfl

/-- C-4.3-IFP (the evaluator's clause: the atom holds iff its value tuple is in the
last stage `X_∞` of the iteration). -/
theorem evalD_ifp {D : List Val} {N : Nat} {S : Struct} {P : Params} {X : Nat} {xs : List (Nat × Srt)}
    {φ : Formula} {ts : List Term} {env : Nat → Val} {ρ : Nat → List (List Val)} :
    evalD D N S P (.ifp X xs φ ts) env ρ =
      atomIn (ts.map (evalT P env)) (ifpLoop (tuples D N (xs.map Prod.snd))
        (fun R a => evalD D N S P φ (bindL env (xs.map Prod.fst) a) (setR ρ X R))) := rfl

theorem if_some_eq {α : Type} {c : Prop} [Decidable c] {a b : α} :
    ((if c then some a else none) = some b) ↔ c ∧ a = b := by
  split <;> simp_all

section MO
variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm] {L : Logic Fm Qm} {p : Nat} {ws ws' : WS Fm Qm}

/-- C-6-MO1. -/
theorem applyOp_register_iff {rs : List Nat} {sorts : List (List Srt)} {mode : Mode} :
    applyOp L p ws (.register rs sorts mode) = some ws' ↔
      (fresh ws.alloc rs && decide (rs.length = sorts.length) && decide (rs ≠ []) &&
        sorts.all (fun ss => ss.all storable)) = true ∧
      { ws with F := ws.F ++ (rs.zip sorts).map (fun e => Fact.rel e.1 p mode e.2),
                alloc := ws.alloc ++ rs, regc := ws.regc ++ rs } = ws' := by
  simp only [applyOp]; exact if_some_eq

/-- C-6-MO2. -/
theorem applyOp_installOp_iff {o : Nat} {code : Code Fm Qm} :
    applyOp L p ws (.installOp o code) = some ws' ↔
      (fresh ws.alloc [o] && codeOK L ws.F code && H2 ws.F (code.heads L) &&
        H1 L ws.F (Fact.idents L (.op o p code)) [o]) = true ∧
      { ws with F := ws.F ++ [.op o p code], alloc := ws.alloc ++ [o] } = ws' := by
  simp only [applyOp]; exact if_some_eq

/-- C-6-MO3. -/
theorem applyOp_seal_iff {r o : Nat} :
    applyOp L p ws (.seal r o) = some ws' ↔
      (owns ws.F p r && (match findOp ws.F o with | some code => decide (r ∈ code.W) | none => false) &&
        (hasMode ws.F r .owner || decide (r ∈ ws.regc)) &&
        H1 L ws.F (Fact.idents L (.seal r o : Fact Fm Qm)) []) = true ∧
      { ws with F := addF ws.F (.seal r o) } = ws' := by
  simp only [applyOp]; exact if_some_eq

/-- C-6-MO4. -/
theorem applyOp_unseal_iff {r o : Nat} :
    applyOp L p ws (.unseal r o) = some ws' ↔
      (owns ws.F p r && hasMode ws.F r .owner) = true ∧
      { ws with F := ws.F.filter (fun f => decide (f ≠ .seal r o)) } = ws' := by
  simp only [applyOp]; exact if_some_eq

/-- C-6-MO9. -/
theorem applyOp_name_iff {s : Str} {r : Nat} :
    applyOp L p ws (.name s r) = some ws' ↔
      (owns ws.F p r && !ws.F.any (fun f => match f with
        | .name p' s' _ => decide (p' = p) && decide (s' = s) | _ => false) &&
        H1 L ws.F (Fact.idents L (.name p s r : Fact Fm Qm)) []) = true ∧
      { ws with F := ws.F ++ [.name p s r] } = ws' := by
  simp only [applyOp]; exact if_some_eq

/-- C-6-MO10. -/
theorem applyOp_unname_iff {s : Str} :
    applyOp L p ws (.unname s) = some ws' ↔
      ws.F.any (fun f => match f with
        | .name p' s' _ => decide (p' = p) && decide (s' = s) | _ => false) = true ∧
      { ws with F := ws.F.filter (fun f => match f with
        | .name p' s' _ => !(decide (p' = p) && decide (s' = s)) | _ => true) } = ws' := by
  simp only [applyOp]; exact if_some_eq

end MO

/-- C-5.2-1: `codeOK` is the conjunction of FS-5.2 (1)–(6) as written in `Core.lean`
(each conjunct quoted there). -/
theorem codeOK_iff {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm] {L : Logic Fm Qm}
    {F : List (Fact Fm Qm)} {c : Code Fm Qm} :
    codeOK L F c =
      (c.W.all (fun h => decide (h ∈ c.Rd)) &&
      c.Rd.all (fun h => !isMetaHead h && registered F h) &&
      refsIn (c.allRefs L) c.Rd &&
      c.G.all (fun e => L.progOK c.Asig.length c.Wsig.length (c.N.map L.arity) false e.2) &&
      c.N.all (L.progOKQ c.Asig.length c.Wsig.length (c.N.map L.arity) false) &&
      (c.Dl ++ c.In).all (fun e => L.progOKQ c.Asig.length c.Wsig.length (c.N.map L.arity) true e.2) &&
      c.Out.all (L.progOKQ c.Asig.length c.Wsig.length (c.N.map L.arity) true) &&
      c.Asig.all storable && c.Wsig.all (fun ss => ss.all storable) &&
      decide (c.Dl.map Prod.fst).Nodup && decide (c.In.map Prod.fst).Nodup &&
      (c.Dl ++ c.In).all (fun e => decide (e.1 ∈ c.W) &&
        match sortsOf F e.1 with
        | some ss => decide (L.outSorts c.Asig e.2 = some ss)
        | none => false)) := rfl

theorem core9_sealed {wsh tb allA : Bool} {ff : Option Str} {fr : Bool} {H I B V H' : List Nat}
    {F' : List FactL} {alloc : List Nat} {Z : List (Nat × List Val × Nat)} {outs : List (List (List Val))}
    (h : core9 wsh tb allA ff fr H I B V F' alloc Z outs = .sealed H') :
    wsh = true ∧ tb = false ∧ allA = true ∧ ff = none ∧ fr = true ∧ H ≠ [] ∧ H' = H := by
  unfold core9 at h
  cases wsh <;> cases tb <;> cases allA <;> cases ff <;> cases fr <;> simp at h ⊢
  all_goals (repeat' (first | (cases h; done) | split at h))
  all_goals first
    | (cases h; simp_all)
    | simp_all

theorem core9_dead {wsh tb allA : Bool} {ff : Option Str} {fr : Bool} {H I B V I' : List Nat}
    {F' : List FactL} {alloc : List Nat} {Z : List (Nat × List Val × Nat)} {outs : List (List (List Val))}
    (h : core9 wsh tb allA ff fr H I B V F' alloc Z outs = .dead I') :
    wsh = true ∧ tb = false ∧ allA = true ∧ ff = none ∧ fr = true ∧ H = [] ∧ I ≠ [] ∧ I' = I := by
  unfold core9 at h
  cases wsh <;> cases tb <;> cases allA <;> cases ff <;> cases fr <;> simp at h ⊢
  all_goals (repeat' (first | (cases h; done) | split at h))
  all_goals first
    | (cases h; simp_all)
    | simp_all

/-- C-7-7S: `sealed(H′)` is returned iff steps 1–6 pass and `H′ = HOf ≠ ∅`. -/
theorem invoke_sealed_spec {σ : StL} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {code : Code Formula Query} (hop : findOp σ.F o = some code) {H' : List Nat}
    (h : invoke L0 σ p o args w zf = .sealed H') :
    H' = HOf code p o args w zf σ.F ∧ HOf code p o args w zf σ.F ≠ [] ∧
      admissible L0 σ (litsI o args w) (zsOf code p args w zf σ.F) = true := by
  rw [invoke_core code p o args w zf σ hop] at h
  obtain ⟨_, _, _, _, h5, h6, h7⟩ := core9_sealed h
  exact ⟨h7, h6, h5⟩

/-- C-7-8: `dead(I)` is returned iff steps 1–7 pass and `I = IOf ≠ ∅`. -/
theorem invoke_dead_spec {σ : StL} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {code : Code Formula Query} (hop : findOp σ.F o = some code) {I' : List Nat}
    (h : invoke L0 σ p o args w zf = .dead I') :
    I' = IOf code p args w zf σ.F ∧ IOf code p args w zf σ.F ≠ [] ∧ HOf code p o args w zf σ.F = [] := by
  rw [invoke_core code p o args w zf σ hop] at h
  obtain ⟨_, _, _, _, _, h6, h7, h8⟩ := core9_dead h
  exact ⟨h8, h7, h6⟩

end Quintessence.C43
