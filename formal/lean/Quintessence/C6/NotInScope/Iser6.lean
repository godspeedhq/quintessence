import Quintessence.C5.Values

/-!
# NOT IN C-6.2 SCOPE — draft 1's Δ-A2 `iser` and the `ser`/`iser` prefix code

Status: **Machine-checked, but out of scope.** C-6 draft 2 (`foundations/candidates/C-6.2.md`)
moved Δ-A2 to the ledger ("considered; not forced"). This file is kept only as a record of what
was proved against draft 1 (Δ-A2, Fix 64). It is imported by nothing in the C-6.2 model.

* `iserV` — `iser(v) := 0x80 ‖ 0x00 ‖ s(v) ‖ leb(|v|)` on `Int`, `⊥` elsewhere;
* `leb_prefix` — minimal LEB128 is a prefix code and injective;
* `serIser_prefix` — `{ser(s)} ∪ {iser(z)}` is a prefix code; `ser_ne_iser`, `iserV_inj`,
  `codes_unique` (unique decodability of concatenations).
-/

set_option linter.unusedVariables false

namespace Quintessence.C6.NotInScope

open Quintessence.C43 (Val Str)
open Quintessence.C5 (leb lebAux serV identPrin)

/-! ## Δ-A2: `iser` (Fix 64) -/

/-- The sign byte `s(v)`. -/
def sgnB (z : Int) : UInt8 := if 0 ≤ z then 0 else 1

/-- The `iser` code of an integer. -/
def iserCode (z : Int) : List UInt8 := [0x80, 0x00, sgnB z] ++ leb z.natAbs

/-- The `ser` code of a string (Fix 49). -/
def serCode (s : Str) : List UInt8 := leb s.length ++ s

/-- **`iser(v)`** if `v : Int`; `⊥` otherwise (`Str`, `Ident`, `Prin`, `Num`, `Bool`, `⊥`). -/
def iserV : Val → Val
  | .int z => .str (iserCode z)
  | _ => .bot

theorem serV_code (s : Str) : serV (.str s) = .str (serCode s) := rfl

theorem iser_examples : iserV (.int 0) = .str [0x80, 0, 0, 0] ∧
    iserV (.int (-5)) = .str [0x80, 0, 1, 5] ∧ iserV (.int 300) = .str [0x80, 0, 0, 172, 2] := by
  decide

theorem iserV_bot_of_identPrin (v : Val) (h : identPrin v = true) : iserV v = .bot := by
  cases v <;> simp [identPrin] at h <;> rfl

theorem iserV_ren (π : Nat → Nat) (a : Val) : iserV (a.ren π) = (iserV a).ren π := by
  cases a <;> rfl

/-! ## The prefix code -/

theorem uint8_ofNat_toNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by simp

theorem uint8_ofNat_inj {m n : Nat} (hm : m < 256) (hn : n < 256) (h : UInt8.ofNat m = UInt8.ofNat n) :
    m = n := by
  have := congrArg UInt8.toNat h
  rw [uint8_ofNat_toNat, uint8_ofNat_toNat] at this
  omega

/-- First byte of a LEB128 code: `n` if `n < 128`, else `n % 128 + 128`. -/
theorem lebAux_succ (f n : Nat) :
    lebAux (f + 1) n = if n < 128 then [UInt8.ofNat n] else UInt8.ofNat (n % 128 + 128) :: lebAux f (n / 128) :=
  rfl

/-- **LEB128 is prefix-free and injective** (for fuels above the argument). -/
theorem lebAux_prefix : ∀ (f g m n : Nat) (r r' : List UInt8), m < f → n < g →
    lebAux f m ++ r = lebAux g n ++ r' → m = n ∧ r = r'
  | 0, _, m, _, _, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | _, 0, _, n, _, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | f + 1, g + 1, m, n, r, r', hm, hn, h => by
    rw [lebAux_succ, lebAux_succ] at h
    by_cases h1 : m < 128 <;> by_cases h2 : n < 128 <;> simp only [h1, h2, if_true, if_false,
      List.cons_append, List.nil_append, List.cons.injEq] at h
    · exact ⟨uint8_ofNat_inj (by omega) (by omega) h.1, h.2⟩
    · have := uint8_ofNat_inj (by omega) (by omega) h.1; omega
    · have := uint8_ofNat_inj (by omega) (by omega) h.1; omega
    · have e1 := uint8_ofNat_inj (by omega) (by omega) h.1
      have ih := lebAux_prefix f g (m / 128) (n / 128) r r' (by omega) (by omega) h.2
      exact ⟨by omega, ih.2⟩

theorem leb_prefix (m n : Nat) (r r' : List UInt8) (h : leb m ++ r = leb n ++ r') : m = n ∧ r = r' :=
  lebAux_prefix (m + 1) (n + 1) m n r r' (by omega) (by omega) h

theorem leb_length_pos (n : Nat) : 1 ≤ (leb n).length := by
  unfold leb; rw [lebAux_succ]; split <;> simp

/-- A LEB128 code of `n ≥ 1` does not start with the byte `0`. -/
theorem lebAux_head_ne_zero (f n : Nat) (hf : n < f) (hn : 1 ≤ n) :
    ∃ b rest, lebAux f n = b :: rest ∧ b ≠ 0 := by
  cases f with
  | zero => omega
  | succ f =>
    rw [lebAux_succ]
    by_cases h : n < 128
    · refine ⟨UInt8.ofNat n, [], by simp [h], ?_⟩
      intro h0
      have := uint8_ofNat_inj (m := n) (n := 0) (by omega) (by omega) h0
      omega
    · refine ⟨UInt8.ofNat (n % 128 + 128), lebAux f (n / 128), by simp [h], ?_⟩
      intro h0
      have := uint8_ofNat_inj (m := n % 128 + 128) (n := 0) (by omega) (by omega) h0
      omega

/-- **No `ser` code begins with `0x80 0x00`.** -/
theorem serCode_not_8000 (s : Str) (rest : List UInt8) : serCode s ≠ 0x80 :: 0x00 :: rest := by
  intro h
  simp only [serCode, leb] at h
  generalize hn : s.length = n at h
  rw [lebAux_succ] at h
  by_cases h1 : n < 128
  · simp only [h1, if_true, List.cons_append, List.nil_append, List.cons.injEq] at h
    have := uint8_ofNat_inj (m := n) (n := 128) (by omega) (by omega) h.1
    omega
  · simp only [h1, if_false, List.cons_append, List.cons.injEq] at h
    have e1 := uint8_ofNat_inj (m := n % 128 + 128) (n := 128) (by omega) (by omega) h.1
    obtain ⟨b, rest', hb, hb0⟩ := lebAux_head_ne_zero n (n / 128) (by omega) (by omega)
    rw [hb] at h
    simp only [List.cons_append, List.cons.injEq] at h
    exact hb0 h.2.1

/-- A code of `ser` or of `iser`. -/
inductive Piece where
  | ser (s : Str)
  | iser (z : Int)
  deriving DecidableEq

def Piece.code : Piece → List UInt8
  | .ser s => serCode s
  | .iser z => iserCode z

theorem sgnB_inj (a b : Int) (h : sgnB a = sgnB b) (ha : a.natAbs = b.natAbs) : a = b := by
  unfold sgnB at h
  split at h <;> split at h <;> first | omega | simp at h

/-- **Δ-A2: `{ser(s)} ∪ {iser(z)}` is a prefix code** (and both maps are injective): if one code
followed by `r` equals another followed by `r′`, the codes come from the same piece and `r = r′`. -/
theorem serIser_prefix (p q : Piece) (r r' : List UInt8) (h : p.code ++ r = q.code ++ r') :
    p = q ∧ r = r' := by
  cases p with
  | ser s =>
    cases q with
    | ser t =>
      simp only [Piece.code, serCode, List.append_assoc] at h
      obtain ⟨hl, h2⟩ := leb_prefix _ _ _ _ h
      obtain ⟨h3, h4⟩ := List.append_inj h2 hl
      exact ⟨by rw [h3], h4⟩
    | iser z =>
      exfalso
      simp only [Piece.code, iserCode, List.cons_append, List.nil_append] at h
      have : serCode s = 0x80 :: 0x00 :: (List.drop 2 (serCode s)) := by
        have hlen : 2 ≤ (serCode s ++ r).length := by rw [h]; simp
        have e : (serCode s ++ r).take 2 = [0x80, 0x00] := by rw [h]; rfl
        by_cases hs : 2 ≤ (serCode s).length
        · rw [List.take_append_of_le_length hs] at e
          conv => lhs; rw [← List.take_append_drop 2 (serCode s), e]
          rfl
        · exfalso
          -- a `ser` code of length ≤ 1 is `[0]` (the empty string)
          simp only [serCode, List.length_append] at hs
          cases s with
          | cons c s => have := leb_length_pos (s.length + 1); simp at hs; omega
          | nil =>
            simp only [serCode, leb, lebAux, List.length_nil] at h
            simp at h
      exact serCode_not_8000 s _ this
  | iser z =>
    cases q with
    | ser s =>
      exfalso
      simp only [Piece.code, iserCode, List.cons_append, List.nil_append] at h
      have : serCode s = 0x80 :: 0x00 :: (List.drop 2 (serCode s)) := by
        have e : (serCode s ++ r').take 2 = [0x80, 0x00] := by rw [← h]; rfl
        by_cases hs : 2 ≤ (serCode s).length
        · rw [List.take_append_of_le_length hs] at e
          conv => lhs; rw [← List.take_append_drop 2 (serCode s), e]
          rfl
        · exfalso
          simp only [serCode, List.length_append] at hs
          cases s with
          | cons c s => have := leb_length_pos (s.length + 1); simp at hs; omega
          | nil =>
            simp only [serCode, leb, lebAux, List.length_nil] at h
            simp at h
      exact serCode_not_8000 s _ this
    | iser w =>
      simp only [Piece.code, iserCode, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      obtain ⟨hs, h2⟩ := h
      obtain ⟨ha, hr⟩ := leb_prefix _ _ _ _ h2
      exact ⟨by rw [sgnB_inj z w hs ha], hr⟩

theorem ser_ne_iser (s : Str) (z : Int) (r r' : List UInt8) : serCode s ++ r ≠ iserCode z ++ r' := by
  intro h
  have := (serIser_prefix (.ser s) (.iser z) r r' h).1
  cases this

theorem iserV_inj (a b : Int) (h : iserV (.int a) = iserV (.int b)) : a = b := by
  simp only [iserV, Val.str.injEq] at h
  have := (serIser_prefix (.iser a) (.iser b) [] [] (by simpa [Piece.code] using h)).1
  cases this; rfl

/-- **Unique decodability** (C-5.6 Δ8's argument extended to `iser`): equal concatenations of
`ser`/`iser` codes have equal pieces. -/
theorem Piece.code_ne_nil (p : Piece) : p.code ≠ [] := by
  cases p with
  | ser s =>
    have := leb_length_pos s.length
    intro h; have h2 := congrArg List.length h
    simp only [Piece.code, serCode, List.length_append, List.length_nil] at h2; omega
  | iser z => simp [Piece.code, iserCode]

theorem codes_unique : ∀ (ps qs : List Piece), ps.flatMap Piece.code = qs.flatMap Piece.code → ps = qs
  | [], [], _ => rfl
  | p :: ps, [], h => by
    exfalso
    simp only [List.flatMap_cons, List.flatMap_nil] at h
    cases hc : p.code with
    | nil => exact Piece.code_ne_nil p hc
    | cons b l => rw [hc] at h; simp at h
  | [], q :: qs, h => by
    exfalso
    simp only [List.flatMap_cons, List.flatMap_nil] at h
    cases hc : q.code with
    | nil => exact Piece.code_ne_nil q hc
    | cons b l => rw [hc] at h; simp at h
  | p :: ps, q :: qs, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := serIser_prefix p q _ _ h
    rw [h1, codes_unique ps qs h2]

end Quintessence.C6.NotInScope
