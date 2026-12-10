import Quintessence.C43.EquivRen

/-!
# Ident renamings of fact lists: defining facts, derived readers, structures

Status: **Machine-checked.** For an injective π fixing `Gen`, every reader of
`F` that the core uses commutes with `F ↦ π·F` (`Fact.ren`): `rows`, `progS`,
`conS`, `idS`, `relOf`, `opOf`, `guardOf`, `grantOf`, `owns`, `hasMode`,
`sortsOf`, `registered`, `findOp`, `fuel`, `sealedBy`, `guardUnder`, `liveRd`,
`Fact.vals`, `Fact.head`, and the list operations (`filter`, `dedup`,
membership, `Nodup`) under an injective map.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C43

/-! ## Generic list facts under an injective map -/

section ListInj
variable {α β : Type}

theorem nodup_map_inj {f : α → β} (hf : ∀ a b, f a = f b → a = b) : ∀ {l : List α}, (l.map f).Nodup ↔ l.Nodup
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.nodup_cons, List.nodup_cons, mem_map_inj hf, nodup_map_inj hf]

theorem filter_map_comm {f : α → β} {p' : β → Bool} {p : α → Bool} (h : ∀ a, p' (f a) = p a) (l : List α) :
    (l.map f).filter p' = (l.filter p).map f := by
  rw [List.filter_map]; congr 1; congr 1; funext a; exact h a

theorem map_eq_self_of {f : α → α} : ∀ {l : List α}, l.map f = l → ∀ a ∈ l, f a = a
  | [], _, a, ha => by simp at ha
  | b :: l, h, a, ha => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact map_eq_self_of h.2 a ha

end ListInj

/-- The renaming of a `GRANT` payload. -/
def GrantP.ren (π : Nat → Nat) (e : GrantP) : GrantP := { e with H := e.H.map π }

section Facts
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b)
include hπ

theorem list_map_inj : ∀ {l1 l2 : List Nat}, l1.map π = l2.map π → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hπ _ _ h.1, list_map_inj h.2]

theorem pinj : ∀ a b, π a = π b ↔ a = b := fun a b => ⟨hπ a b, fun h => h ▸ rfl⟩

theorem mem_ren_iff {F : List FactL} {f : FactL} : Fact.ren π f ∈ F.map (Fact.ren π) ↔ f ∈ F :=
  mem_map_inj (Fact.ren_inj hπ)

theorem mem_mapπ_iff {l : List Nat} {i : Nat} : π i ∈ l.map π ↔ i ∈ l := mem_map_inj hπ

theorem rows_ren (F : List FactL) (h : Nat) : rows (F.map (Fact.ren π)) (π h) = renLL π (rows F h) := by
  unfold rows renLL
  rw [List.filterMap_map, List.map_filterMap]
  congr 1; funext f
  cases f <;> simp [Fact.ren, pinj hπ, apply_ite]

theorem progS_ren (F : List FactL) (Rd : List Nat) (r : Ref) :
    progS (F.map (Fact.ren π)) (Rd.map π) (r.ren π) = renLL π (progS F Rd r) := by
  cases r with
  | pre h => by_cases hh : h ∈ Rd <;> simp [progS, Ref.ren, hh, mem_mapπ_iff hπ, rows_ren hπ, renLL]
  | _ => rfl

theorem conS_ren (F F' dm dp : List FactL) (r : Ref) :
    conS (F.map (Fact.ren π)) (F'.map (Fact.ren π)) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)) (r.ren π) =
      renLL π (conS F F' dm dp r) := by
  cases r <;> simp [conS, Ref.ren, rows_ren hπ]

theorem idS_ren (F : List FactL) (r : Ref) :
    idS (F.map (Fact.ren π)) (r.ren π) = renLL π (idS F r) := by
  unfold idS
  have := conS_ren hπ F F [] [] r
  simpa using this

theorem relOf_ren (F : List FactL) (i : Nat) : relOf (F.map (Fact.ren π)) (π i) = relOf F i := by
  unfold relOf
  rw [List.filterMap_map]
  congr 2; funext f
  cases f <;> simp [Fact.ren, pinj hπ]

theorem opOf_ren (F : List FactL) (i : Nat) :
    opOf (F.map (Fact.ren π)) (π i) = (opOf F i).map (fun e => (e.1, Code.ren π e.2)) := by
  unfold opOf
  rw [← uniq?_map (fun a b h => by
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    simp only [Prod.mk.injEq] at h
    rw [h.1, Code.ren_inj hπ _ _ h.2])]
  rw [List.filterMap_map, List.map_filterMap]
  congr 2; funext f
  cases f <;> simp [Fact.ren, pinj hπ, apply_ite]

theorem guardOf_ren (F : List FactL) (i : Nat) :
    guardOf (F.map (Fact.ren π)) (π i) = (guardOf F i).map (fun e => (e.1, π e.2.1, Formula.ren π e.2.2)) := by
  unfold guardOf
  rw [← uniq?_map (fun a b h => by
    obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
    simp only [Prod.mk.injEq] at h
    rw [h.1, hπ _ _ h.2.1, Formula.ren_inj hπ _ _ h.2.2])]
  rw [List.filterMap_map, List.map_filterMap]
  congr 2; funext f
  cases f <;> simp [Fact.ren, pinj hπ, apply_ite]

theorem grantOf_ren (F : List FactL) (i : Nat) :
    grantOf (F.map (Fact.ren π)) (π i) = (grantOf F i).map (GrantP.ren π) := by
  unfold grantOf
  rw [← uniq?_map (fun a b h => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := a; obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := b
    simp only [GrantP.ren, GrantP.mk.injEq] at h
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h
    rw [e1, e2, list_map_inj hπ e3, e4, e5, e6, e7])]
  rw [List.filterMap_map, List.map_filterMap]
  congr 2; funext f
  cases f <;> simp [Fact.ren, pinj hπ, apply_ite, GrantP.ren]

theorem owns_ren (F : List FactL) (p r : Nat) : owns (F.map (Fact.ren π)) p (π r) = owns F p r := by
  unfold owns; rw [relOf_ren hπ]

theorem hasMode_ren (F : List FactL) (r : Nat) (m : Mode) : hasMode (F.map (Fact.ren π)) (π r) m = hasMode F r m := by
  unfold hasMode; rw [relOf_ren hπ]

theorem sortsOf_ren (F : List FactL) (r : Nat) : sortsOf (F.map (Fact.ren π)) (π r) = sortsOf F r := by
  unfold sortsOf; rw [relOf_ren hπ]

theorem registered_ren (F : List FactL) (r : Nat) : registered (F.map (Fact.ren π)) (π r) = registered F r := by
  unfold registered; rw [relOf_ren hπ]

theorem findOp_ren (F : List FactL) (o : Nat) : findOp (F.map (Fact.ren π)) (π o) = (findOp F o).map (Code.ren π) := by
  unfold findOp; rw [opOf_ren hπ]; cases opOf F o <;> rfl

theorem fuel_ren (F : List FactL) (g δ : Nat) : fuel (F.map (Fact.ren π)) (π g) δ = fuel F g δ := by
  unfold fuel; rw [grantOf_ren hπ]; cases grantOf F g <;> rfl

theorem sealedBy_ren (F : List FactL) (h o : Nat) : sealedBy (F.map (Fact.ren π)) (π h) (π o) = sealedBy F h o := by
  unfold sealedBy
  exact decide_eq_decide.2 (mem_ren_iff hπ (f := Fact.seal h o))

theorem guardUnder_ren (F : List FactL) (g : Nat) : guardUnder (F.map (Fact.ren π)) (π g) = guardUnder F g := by
  unfold guardUnder; rw [List.any_map]; congr 1; funext f
  cases f <;> simp [Fact.ren, pinj hπ]

theorem vals_ren (f : FactL) : (Fact.ren π f).vals = f.vals.map π := by
  cases f <;> simp [Fact.ren, Fact.vals]

end Facts

section FactsG
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
include hπ hG

theorem liveRd_ren (Rd : List Nat) (F : List FactL) :
    liveRd (Rd.map π) (F.map (Fact.ren π)) = (liveRd Rd F).map π := by
  unfold liveRd
  rw [filter_map_comm (p := fun f => f.isUser && decide (f.head ∈ Rd)) (fun f => by
    simp only [Fact.head_ren hG, mem_mapπ_iff hπ]; cases f <;> rfl)]
  simp [List.flatMap_map, List.map_flatMap, vals_ren hπ]

end FactsG

end Quintessence.C43
