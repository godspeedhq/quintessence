import Quintessence.C45.Model

/-!
# C-4.7 faithfulness lemmas, FS-1 to FS-5 (F-018)

Status: **Machine-checked.** One lemma (or vector) per part-A row of
`foundations/candidates/C-4.7.md` §4.0 that carries `MATCH-PENDING-LEMMA` and
names a check on the substrate or the logic (rows C-1.*, C-2.1, C-3-FACTS, C-4.*,
C-5.1). Each statement is the clause of FS⁷ as the row's check cell writes it, on
the definitions Model-C4.5 uses (C43 `Logic.lean`, `Core.lean`, `L0.lean`, which
Model-C4.4 and Model-C4.5 do not change).

**A false row.** `tcReach_iff` (row C-4.3-TC), as the clause states it, is false:
`tcReach` does not require the start tuple `ā₀ = val(s̄)` to be in `D_{s̄}`. The
statement is recorded as `tcReach_iff_stmt` and refuted by `tcReach_iff_false`; the
formula-level counterexamples are `Cex.tc_start_bot` and `Cex.tc_start_outside_D`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C47.Faith

open Quintessence.C43

/-! ## C-1.2-SORTS -/

/-- C-1.2-SORTS: "The **storable sorts** are `Ident`, `Int`, `Str`, `Bool` and
`Prin`. The counting sort `Num` occurs only in formulas." -/
theorem storable_iff (s : Srt) : storable s = true ↔ s ≠ .num := by
  cases s <;> simp [storable]

/-- C-1.2-SORTS vector: `Srt` has exactly `ident, int, str, bool, prin, num`
(exhaustive, pairwise distinct). `⊥` has no sort (`Val.srt? .bot = none`). -/
theorem srt_ctors :
    (∀ s : Srt, s = .ident ∨ s = .int ∨ s = .str ∨ s = .bool ∨ s = .prin ∨ s = .num) ∧
    [Srt.ident, .int, .str, .bool, .prin, .num].Nodup ∧ Val.bot.srt? = none := by
  refine ⟨fun s => by cases s <;> simp, by decide, rfl⟩

/-! ## C-1.3: Β₀ operations -/

/-- C-1.3-LT, case `Int`: "`v < v′` holds iff both are `Int` and `v < v′` numerically". -/
theorem ltV_int (a b : Int) : ltV (.int a) (.int b) = true ↔ a < b := by simp [ltV]

/-- FS-1.3 bytewise lexicographic order on `Str`, "with a proper prefix smaller",
written out: either the strings first differ at some byte, and `v`'s byte is smaller,
or `v` is a proper prefix of `v′`. -/
def StrLexLt (a b : Str) : Prop :=
  (∃ p : Str, ∃ c d : UInt8, ∃ r s : Str, a = p ++ c :: r ∧ b = p ++ d :: s ∧ c < d) ∨
  (∃ s : Str, s ≠ [] ∧ b = a ++ s)

theorem lex_iff_strLexLt : ∀ (a b : Str), List.Lex (· < ·) a b ↔ StrLexLt a b
  | [], b => by
    constructor
    · intro h
      cases h with
      | nil => exact Or.inr ⟨_, List.cons_ne_nil _ _, rfl⟩
    · rintro (⟨p, c, d, r, s, h1, -, -⟩ | ⟨s, hs, h⟩)
      · cases p <;> simp at h1
      · simp only [List.nil_append] at h
        rw [h]
        cases s with
        | nil => exact absurd rfl hs
        | cons x l => exact List.Lex.nil
  | x :: a, [] => by
    constructor
    · intro h; cases h
    · rintro (⟨p, c, d, r, s, -, h2, -⟩ | ⟨s, hs, h⟩)
      · cases p <;> simp at h2
      · simp at h
  | x :: a, y :: b => by
    constructor
    · intro h
      cases h with
      | rel hxy => exact Or.inl ⟨[], x, y, a, b, rfl, rfl, hxy⟩
      | cons h' =>
        rcases (lex_iff_strLexLt a b).1 h' with ⟨p, c, d, r, s, h1, h2, h3⟩ | ⟨s, hs, h⟩
        · exact Or.inl ⟨x :: p, c, d, r, s, by simp [h1], by simp [h2], h3⟩
        · exact Or.inr ⟨s, hs, by simp [h]⟩
    · rintro (⟨p, c, d, r, s, h1, h2, h3⟩ | ⟨s, hs, h⟩)
      · cases p with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h1 h2
          obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, rfl⟩ := h2
          exact List.Lex.rel h3
        | cons z p =>
          simp only [List.cons_append, List.cons.injEq] at h1 h2
          obtain ⟨rfl, h1⟩ := h1; obtain ⟨rfl, h2⟩ := h2
          exact List.Lex.cons ((lex_iff_strLexLt a b).2 (Or.inl ⟨p, c, d, r, s, h1, h2, h3⟩))
      · simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        exact List.Lex.cons ((lex_iff_strLexLt a b).2 (Or.inr ⟨s, hs, h⟩))

/-- C-1.3-LT, case `Str`: "both are `Str` and `v` precedes `v′` bytewise
lexicographically, with a proper prefix smaller". -/
theorem ltV_str (a b : Str) : ltV (.str a) (.str b) = true ↔ StrLexLt a b := by
  simp only [ltV, decide_eq_true_eq]
  exact lex_iff_strLexLt a b

/-- C-1.3-LT, case `Num`: "or both are `Num` and `v < v′`". -/
theorem ltV_num (a b : Nat) : ltV (.num a) (.num b) = true ↔ a < b := by simp [ltV]

/-- C-1.3-LT, every other case: "In every other case, including `Bool`, `Ident`,
`Prin` and mixed sorts, it is false" (and so for `⊥`). -/
theorem ltV_else (a b : Val) (hi : ¬ ∃ x y, a = .int x ∧ b = .int y)
    (hs : ¬ ∃ x y, a = .str x ∧ b = .str y) (hn : ¬ ∃ x y, a = .num x ∧ b = .num y) :
    ltV a b = false := by
  cases a <;> cases b <;> simp_all [ltV]

/-- C-1.3-LT vector: a proper prefix is smaller; the first differing byte decides. -/
theorem ltV_prefix : ltV (.str [1]) (.str [1, 0]) = true ∧ ltV (.str [2]) (.str [1, 0]) = false := by
  decide

/-- C-1.3-ARITH: "`v + v′` … the integer sum … if both are `Int`". -/
theorem addV_int (a b : Int) : addV (.int a) (.int b) = .int (a + b) := rfl

/-- C-1.3-ARITH: "… and `⊥` otherwise". -/
theorem addV_else (a b : Val) (h : ¬ ∃ x y, a = .int x ∧ b = .int y) : addV a b = .bot := by
  cases a <;> cases b <;> simp_all [addV]

theorem subV_int (a b : Int) : subV (.int a) (.int b) = .int (a - b) := rfl

theorem subV_else (a b : Val) (h : ¬ ∃ x y, a = .int x ∧ b = .int y) : subV a b = .bot := by
  cases a <;> cases b <;> simp_all [subV]

/-- C-1.3-LEN: "`len(v)` is the number of bytes of `v` if `v : Str`". -/
theorem lenV_str (s : Str) : lenV (.str s) = .int s.length := rfl

/-- C-1.3-LEN: "… and `⊥` otherwise". -/
theorem lenV_else (v : Val) (h : ∀ s, v ≠ .str s) : lenV v = .bot := by
  cases v <;> simp_all [lenV]

/-! ## C-1.4: cells and core sizes -/

/-- C-1.4-CELLS: "`cells_u(z) = 1 + ⌊bitlen(|z|)/u⌋` for `z : Int`". -/
theorem cellsV_int (u : Nat) (z : Int) : cellsV u (.int z) = 1 + bitlen z.natAbs / u := rfl

/-- C-1.4-CELLS: "`cells_u(s) = 1 + ⌊8·|s|/u⌋` for `s : Str`". -/
theorem cellsV_str (u : Nat) (s : Str) : cellsV u (.str s) = 1 + 8 * s.length / u := rfl

/-- C-1.4-CELLS: "`cells_u(v) = 1` for `v` of sort `Ident`, `Bool`, `Prin` or `Num`,
and `cells_u(⊥) = 1`". -/
theorem cellsV_else (u : Nat) (v : Val) (hi : ∀ z, v ≠ .int z) (hs : ∀ s, v ≠ .str s) :
    cellsV u v = 1 := by
  cases v <;> simp_all [cellsV]

/-- C-1.4-CELLS: "`bitlen(0) = 0` and `bitlen(m) = ⌊log₂ m⌋ + 1` for `m ≥ 1`". -/
theorem bitlen_spec : bitlen 0 = 0 ∧ ∀ m > 0, bitlen m = Nat.log2 m + 1 := by
  refine ⟨rfl, fun m hm => ?_⟩
  simp [bitlen, Nat.pos_iff_ne_zero.1 hm]

/-- `Nat.log2 m` is `⌊log₂ m⌋`: `2^(bitlen m − 1) ≤ m < 2^(bitlen m)` for `m ≥ 1`. -/
theorem bitlen_floor (m : Nat) (hm : 0 < m) : 2 ^ (bitlen m - 1) ≤ m ∧ m < 2 ^ bitlen m := by
  rw [bitlen_spec.2 m hm, Nat.add_sub_cancel]
  exact ⟨Nat.log2_self_le (Nat.pos_iff_ne_zero.1 hm), Nat.lt_log2_self⟩

/-- C-1.4-TUPLE: "for a tuple, `cells_u(v₁, …, v_k) = 1 + Σᵢ cells_u(vᵢ)`". -/
theorem cellsT_spec (u : Nat) (vs : List Val) : cellsT u vs = 1 + (vs.map (cellsV u)).sum := rfl

/-- C-1.4-W: "`‖w‖ := Σ_{(j, t̄) ∈ w} cells₆₄(t̄)`", `w` a finite **set** (FS-4.3). -/
theorem wCells_spec (w : List (Nat × List Val)) :
    wCells w = ((dedup w).map (fun e => cellsT 64 e.2)).sum := rfl

/-- C-1.4-FX: "`‖F|X‖ := Σ_{f ∈ F|X} cells₆₄(f)`", `F|X` the user facts of `F` with
head in `X` (a set), and "`cells_u(h(v̄)) = cells_u(v̄)`". -/
theorem rdCells_spec {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm] (F : List (Fact Fm Qm))
    (X : List Nat) :
    rdCells F X = ((dedup (F.filter (fun f => f.isUser && decide (f.head ∈ X)))).map
      (fun f => match f with | .user _ vs => cellsT 64 vs | _ => 0)).sum := rfl

/-! ## C-2.1, C-3: facts -/

/-- C-2.1-FACT vector: a fact is a user fact or one of the six meta facts
(exhaustive). -/
theorem fact_ctors {Fm Qm : Type} (f : Fact Fm Qm) :
    (∃ h vs, f = .user h vs) ∨ (∃ r p m s, f = .rel r p m s) ∨ (∃ o p c, f = .op o p c) ∨
    (∃ r o, f = .seal r o) ∨ (∃ c p g κ, f = .guard c p g κ) ∨
    (∃ g a b H k b0 b1 rev, f = .grant g a b H k b0 b1 rev) ∨ (∃ p s r, f = .name p s r) := by
  cases f <;> simp

/-- C-3-FACTS vector: the argument lists of the six meta facts are those of FS-3
(`REL(r, p, mode, sorts)`, `OP(o, p, code)`, `SEAL(r, o)`, `GUARD(c, p, g, code)`,
`GRANT(g, a, b, H, kind, b₀, b₁, rev)` with no `C`, `NAME(p, s, r)` with `s : Str`),
checked by type ascription; `mode ∈ {frozen, owner}`, `kind ∈ {state, transition}`. -/
theorem meta_ctor_arity {Fm Qm : Type} :
    (Fact.rel : Nat → Nat → Mode → List Srt → Fact Fm Qm) = Fact.rel ∧
    (Fact.op : Nat → Nat → Code Fm Qm → Fact Fm Qm) = Fact.op ∧
    (Fact.seal : Nat → Nat → Fact Fm Qm) = Fact.seal ∧
    (Fact.guard : Nat → Nat → Nat → Fm → Fact Fm Qm) = Fact.guard ∧
    (Fact.grant : Nat → Nat → Nat → List Nat → Kind → Nat → Nat → Bool → Fact Fm Qm) = Fact.grant ∧
    (Fact.name : Nat → Str → Nat → Fact Fm Qm) = Fact.name ∧
    (∀ m : Mode, m = .frozen ∨ m = .owner) ∧ (∀ k : Kind, k = .state ∨ k = .transition) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun m => by cases m <;> simp, fun k => by cases k <;> simp⟩

/-! ## C-4.1, C-4.2: syntax -/

/-- C-4.1-REFS vector: `h`, `h^post`, `h^ins`, `h^del`. -/
theorem ref_ctors (r : Ref) :
    (∃ h, r = .pre h) ∨ (∃ h, r = .post h) ∨ (∃ h, r = .ins h) ∨ (∃ h, r = .del h) := by
  cases r <;> simp

/-- C-4.1-PARAMS / FS-4.2 terms vector: variables, constants, `$i`, `z_j(t̄)`,
`principal`, `t + t′`, `t − t′`, `len(t)`. -/
theorem term_ctors (t : Term) :
    (∃ x, t = .var x) ∨ (∃ v, t = .const v) ∨ (∃ i, t = .arg i) ∨ (∃ j xs, t = .mint j xs) ∨
    t = .principal ∨ (∃ a b, t = .add a b) ∨ (∃ a b, t = .sub a b) ∨ (∃ a, t = .len a) := by
  cases t <;> simp

/-- C-4.1-PARAMS, C-4.2-ATOMS, C-4.2-FORMS vector: atoms `R(t̄)` (head reference,
`WIT_j`, relation variable), `t = t′`, `t < t′`, `invoked = o`, `invoked = ⊥`; closure
under `¬, ∧, ∨, ∃x:s, ∀x:s`, IFP, TC, count, sum (exhaustive). -/
theorem formula_ctors (φ : Formula) :
    (∃ r ts, φ = .rel r ts) ∨ (∃ j ts, φ = .wit j ts) ∨ (∃ X ts, φ = .xrel X ts) ∨
    (∃ a b, φ = .eq a b) ∨ (∃ a b, φ = .lt a b) ∨ (∃ o, φ = .invk o) ∨ φ = .invkBot ∨
    (∃ ψ, φ = .neg ψ) ∨ (∃ ψ χ, φ = .conj ψ χ) ∨ (∃ ψ χ, φ = .disj ψ χ) ∨
    (∃ x s ψ, φ = .ex x s ψ) ∨ (∃ x s ψ, φ = .all x s ψ) ∨
    (∃ X xs ψ ts, φ = .ifp X xs ψ ts) ∨ (∃ xs ys ψ ss ts, φ = .tc xs ys ψ ss ts) ∨
    (∃ t xs ψ, φ = .count t xs ψ) ∨ (∃ t xs u ψ, φ = .sum t xs u ψ) := by
  cases φ <;> simp

/-- C-4.1-CTX-C: the constraint context allows no `$i`, `WIT_j`, `z_j`. -/
theorem cvocab_iff (φ : Formula) :
    L0.cvocab φ = true ↔ φ.args = [] ∧ φ.mints = [] ∧ φ.wits = [] := by
  simp [L0, List.isEmpty_iff, Bool.and_eq_true, and_assoc]

/-- C-4.2-QUERY: "The variables of `x̄` are pairwise distinct" (a query with output
sorts has distinct bound variables). -/
theorem outSorts_some {asig : List Srt} {q : Query} {ss : List Srt}
    (h : Query.outSorts asig q = some ss) : (q.xs.map Prod.fst).Nodup := by
  unfold Query.outSorts at h
  by_cases hn : (q.xs.map Prod.fst).Nodup
  · exact hn
  · simp [hn] at h

/-- C-4.2-WF (𝓛0, syntactic only): indices in range, no `invoked` atom in program
formulas, and `z_j(t̄)` allowed only where `mOK`, with `|t̄|` the output arity of `q_j`. -/
theorem progOK_iff (nA nW : Nat) (ars : List Nat) (mOK : Bool) (φ : Formula) :
    φ.progOK nA nW ars mOK = true ↔
      (∀ i ∈ φ.args, i < nA) ∧ (∀ j ∈ φ.wits, j < nW) ∧ φ.usesInvk = false ∧
      (if mOK then ∀ e ∈ φ.mintAr, ars[e.1]? = some e.2 else φ.mintAr = []) := by
  unfold Formula.progOK
  cases mOK <;> simp [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff, and_assoc]

/-! ## C-4.3: semantics -/

/-- C-4.3-WIT: "`WIT_j` denotes `{t̄ : (j, t̄) ∈ w}`". -/
theorem witRel_spec (P : Params) (j : Nat) (t : List Val) : t ∈ witRel P j ↔ (j, t) ∈ P.wit := by
  unfold witRel
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j', t'⟩, ⟨h, rfl⟩, rfl⟩; exact h
  · intro h; exact ⟨(j, t), ⟨h, rfl⟩, rfl⟩

/-- C-4.3-UARG (by `rfl`): `$i` reads `args[i]`, defaulting to `⊥`. -/
theorem evalT_arg (P : Params) (env : Nat → Val) (i : Nat) :
    evalT P env (.arg i) = P.args.getD i .bot := rfl

/-- C-4.3-UARG: "An out-of-range `$i` denotes `⊥`". -/
theorem evalT_arg_oob (P : Params) (env : Nat → Val) (i : Nat) (h : P.args.length ≤ i) :
    evalT P env (.arg i) = .bot := by
  simp [evalT, List.getD, List.getElem?_eq_none h]

/-- C-4.3-UVAR (by `rfl`): "A variable that no enclosing binder assigns denotes `⊥`"
(the initial environment of `eval` and `evalQ`). -/
theorem env0_bot (x : Nat) : env0 x = .bot := rfl

/-- C-4.3-UVAR: a binder assigns only its own variables. -/
theorem bindL_other (env : Nat → Val) : ∀ (xs : List Nat) (vs : List Val) (x : Nat), x ∉ xs →
    bindL env xs vs x = env x
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | y :: xs, v :: vs, x, hx => by
    simp only [List.mem_cons, not_or] at hx
    simp only [bindL]
    rw [bindL_other (setE env y v) xs vs x hx.2]
    simp [setE, hx.1]

/-- C-4.3-SERR: "`R(t̄)` holds iff no component of `val(t̄)` is `⊥` and
`val(t̄) ∈ S(R)`". -/
theorem atomIn_spec (vs : List Val) (R : List (List Val)) :
    atomIn vs R = true ↔ noBot vs = true ∧ vs ∈ R := by
  simp [atomIn]

theorem noBot_iff (vs : List Val) : noBot vs = true ↔ Val.bot ∉ vs := by
  unfold noBot
  simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · intro h hb; simpa [Val.isBot] using h _ hb
  · intro h v hv; cases v <;> simp_all [Val.isBot]

/-- C-4.3-SORTED: "`N := |D|^a`, where `a := max(1, …)`" (by `rfl`). -/
theorem numBound_spec (D : List Val) (φ : Formula) : numBound D φ = D.length ^ max 1 φ.cntAr := rfl

/-- C-4.3-SORTED: "`D_s := {v ∈ D : sort(v) = s}` for storable `s`.
`D_Num := {0, 1, …, N}`". -/
theorem mem_domS (D : List Val) (N : Nat) (s : Srt) (v : Val) :
    v ∈ domS D N s ↔ if s = .num then ∃ n ≤ N, v = .num n else v ∈ D ∧ v.srt? = some s := by
  unfold domS
  by_cases hs : s = .num
  · subst hs
    simp only [ite_true, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨n, hn, rfl⟩; exact ⟨n, by omega, rfl⟩
    · rintro ⟨n, hn, rfl⟩; exact ⟨n, by omega, rfl⟩
  · simp [hs, List.mem_filter]

/-- C-4.3-OUTD vector: "A Β₀ term may denote a value outside `D`. Comparisons on it
are still evaluated": `len("ab") < 3` holds although `2 ∉ D = {"ab", 3}`. -/
theorem evalT_unrestricted :
    dom (.lt (.len (.const (.str [97, 98]))) (.const (.int 3))) [] (fun _ => [])
        ⟨[], [], [], .prin 0, none⟩ = [.str [97, 98], .int 3] ∧
    eval (.lt (.len (.const (.str [97, 98]))) (.const (.int 3))) (fun _ => [])
        ⟨[], [], [], .prin 0, none⟩ = true := by
  decide

/-- C-4.3-TC, the clause as the row states it ("`↔ ∃ k ≥ 1, ∃ path ā₀ … ā_k in
D_{s̄}`, consecutive edges"), for `tcReach cands edge s` (`cands` = `D_{s̄}`):
`b` is reached from `s` iff there is a path `ā₀ = s, …, ā_k = b`, `k ≥ 1`, every
`āᵢ ∈ cands`, with an edge between consecutive tuples. -/
def tcReach_iff_stmt : Prop :=
  ∀ (cands : List (List Val)) (edge : List Val → List Val → Bool) (s b : List Val),
    b ∈ tcReach cands edge s ↔
      ∃ path : List (List Val), path.length ≥ 2 ∧ path.head? = some s ∧ path.getLast? = some b ∧
        (∀ a ∈ path, a ∈ cands) ∧
        ∀ i, i + 1 < path.length → ∃ a a', path[i]? = some a ∧ path[i + 1]? = some a' ∧ edge a a' = true

/-- **C-4.3-TC is FALSE on the model** (`tcReach_iff`). `tcReach` never checks that
the start `ā₀ = val(s̄)` is in `D_{s̄}`: from `s = [2] ∉ cands = {[5]}` with every
edge present, `[5]` is reached, but no path with every `āᵢ ∈ cands` starts at `[2]`. -/
theorem tcReach_iff_false : ¬ tcReach_iff_stmt := by
  intro h
  have hm : [Val.int 5] ∈ tcReach [[.int 5]] (fun _ _ => true) [.int 2] := by decide
  obtain ⟨path, -, hh, -, hc, -⟩ := (h [[.int 5]] (fun _ _ => true) [.int 2] [.int 5]).1 hm
  cases path with
  | nil => simp at hh
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have := hc _ List.mem_cons_self
    simp at this

namespace Cex

/-- **C-4.3-TC counterexample at formula level (`⊥` start).** With no arguments,
`$0` denotes `⊥` (FS-4.3), which is never in `D`, so FS-4.3's TC clause (every
`āᵢ ∈ D_{s̄}`, `ā₀ = val(s̄)`) makes `[TC_{x,y} y = y]($0, 5)` false. The model
evaluates it to `true`. -/
theorem tc_start_bot :
    eval (.tc [(0, .int)] [(1, .int)] (.eq (.var 1) (.var 1)) [.arg 0] [.const (.int 5)])
      (fun _ => []) ⟨[], [], [], .prin 0, none⟩ = true := by
  decide

/-- **C-4.3-TC counterexample at formula level (start outside `D`).** `len("ab") = 2`
is not in `D = {"ab", 5}`, so `[TC_{x,y} y = y](len("ab"), 5)` is false by FS-4.3;
the model evaluates it to `true`. -/
theorem tc_start_outside_D :
    dom (.tc [(0, .int)] [(1, .int)] (.eq (.var 1) (.var 1)) [.len (.const (.str [97, 98]))]
        [.const (.int 5)]) [] (fun _ => []) ⟨[], [], [], .prin 0, none⟩ = [.str [97, 98], .int 5] ∧
    eval (.tc [(0, .int)] [(1, .int)] (.eq (.var 1) (.var 1)) [.len (.const (.str [97, 98]))]
      [.const (.int 5)]) (fun _ => []) ⟨[], [], [], .prin 0, none⟩ = true := by
  decide

end Cex

/-! ## C-4.5, C-5.1 -/

/-- C-4.5-STATEC: "every head reference in `c` is an `h^post` reference; and `c`
contains no `principal` term and no `invoked` atom". -/
theorem stateC_iff (φ : Formula) :
    φ.stateC = true ↔ (∀ r ∈ φ.refs, isPost r = true) ∧ φ.usesPrin = false ∧ φ.usesInvk = false := by
  simp [Formula.stateC, Bool.and_eq_true, List.all_eq_true, and_assoc]

/-- C-5.1-CODE vector: `code = (Asig, W, Rd, Wsig, β, G, N, Dl, In, Out)` with the
field types of FS-5.1, checked by type ascription. -/
theorem code_fields {Fm Qm : Type} :
    (Code.mk : List Srt → List Nat → List Nat → List (List Srt) → Nat × Nat × Nat →
      List (Str × Fm) → List Qm → List (Nat × Qm) → List (Nat × Qm) → List Qm → Code Fm Qm) =
      Code.mk := rfl

end Quintessence.C47.Faith
