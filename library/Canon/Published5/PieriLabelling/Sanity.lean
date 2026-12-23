/-
Tests for the Pieri rule for one box.
-/
import Canon.Lemmas.Published5.PieriUnique
import Canon.Lemmas.Published5.VectorPieri

/-!
# Tests for the Pieri rule

The object `V` is the one of the diagram with one box, the rule for one row holds for the powers of
an object all of whose powers are simple, and a tensor product with two labels is not simple but the
direct sum of their objects.  The simple comodules of quantum `SL_n` in the tensor powers of its
vector comodule obey the rule.
-/

namespace Published5.PieriLabellingSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory OneBox

section General

variable {C : Type*} [Category C] [HasZeroMorphisms C] [MonoidalCategory C] {S : Set YoungDiagram}
  {V : C} {X : YoungDiagram → C}

/-- The unit object is simple. -/
theorem simple_unit (h : IsPieriLabelling S V X) : Simple (𝟙_ C) := by
  have := h.simple ⊥ h.unit.1
  exact Simple.of_iso h.unit.2.some

/-- The object of the diagram with one box is `V`. -/
theorem nonempty_iso_box (h : IsPieriLabelling S V X) (hS : column 1 ∈ S) :
    Nonempty (X (column 1) ≅ V) := by
  obtain ⟨_, ⟨e⟩⟩ := h.tensor ⊥ h.unit.1
  let _ : Unique {ν : YoungDiagram // ν ∈ S ∧ ⊥ ≤ ν ∧ ν.card = (⊥ : YoungDiagram).card + 1} :=
    { default := ⟨column 1, hS, bot_le, card_column 1⟩
      uniq := fun ν => Subtype.ext (eq_column_of_card_one ν.2.2.2) }
  exact ⟨(biproductUniqueIso fun ν : {ν : YoungDiagram // ν ∈ S ∧ ⊥ ≤ ν ∧
    ν.card = (⊥ : YoungDiagram).card + 1} => X ν).symm ≪≫ e.symm ≪≫
      whiskerRightIso h.unit.2.some.symm V ≪≫ λ_ V⟩

/-- If no label arises from `μ` by adding one box, then `V` annihilates the object of `μ`. -/
theorem isZero_tensor (h : IsPieriLabelling S V X) {μ : YoungDiagram} (hμ : μ ∈ S)
    (hν : ∀ ν ∈ S, ¬ Adds μ ν) : IsZero (X μ ⊗ V) := by
  obtain ⟨_, ⟨e⟩⟩ := h.tensor μ hμ
  refine IsZero.of_iso ?_ e
  rw [IsZero.iff_id_eq_zero]
  exact biproduct.hom_ext _ _ fun j => (hν j.1 j.2.1 j.2.2).elim

/-- **One row.** If all tensor powers of `V` are simple, then they obey the Pieri rule, labelled by
the diagrams with at most one row. -/
theorem one_row (hV : ∀ m, Simple ((fun Y : C => Y ⊗ V)^[m] (𝟙_ C))) :
    IsPieriLabelling {μ | μ.colLen 0 ≤ 1} V fun μ => (fun Y : C => Y ⊗ V)^[μ.card] (𝟙_ C) where
  unit := ⟨(colLen_le_card ⊥).trans (Nat.zero_le 1), ⟨Iso.refl _⟩⟩
  simple μ _ := hV μ.card
  tensor μ hμ := by
    have hle : μ ≤ (column (μ.card + 1)).transpose := by
      conv_lhs => rw [eq_row_of_colLen_le_one hμ]
      exact YoungDiagram.transpose_le_iff.2 fun c hc => by
        rw [mem_column] at hc ⊢
        exact ⟨hc.1.trans (Nat.lt_succ_self _), hc.2⟩
    have hrow : (column (μ.card + 1)).transpose.colLen 0 ≤ 1 := by
      rw [YoungDiagram.colLen_transpose]
      exact not_lt.1 fun h =>
        absurd (mem_column.1 (YoungDiagram.mem_iff_lt_rowLen.2 h)).2 one_ne_zero
    have hcard : (column (μ.card + 1)).transpose.card = μ.card + 1 :=
      (card_transpose _).trans (card_column _)
    let _ : Unique {ν : YoungDiagram // ν ∈ {μ : YoungDiagram | μ.colLen 0 ≤ 1} ∧ μ ≤ ν ∧
        ν.card = μ.card + 1} :=
      { default := ⟨(column (μ.card + 1)).transpose, hrow, hle, hcard⟩
        uniq := fun ν => Subtype.ext (by rw [eq_row_of_colLen_le_one ν.2.1, ν.2.2.2]) }
    refine ⟨inferInstance, ⟨eqToIso ?_ ≪≫ (biproductUniqueIso _).symm⟩⟩
    change _ = (fun Y : C => Y ⊗ V)^[(column (μ.card + 1)).transpose.card] (𝟙_ C)
    rw [hcard, Function.iterate_succ_apply']

/-- If exactly two labels arise from `μ` by adding one box, then the tensor product of the object of
`μ` with `V` is the direct sum of their objects. -/
theorem nonempty_iso_biprod [HasBinaryBiproducts C] (h : IsPieriLabelling S V X)
    {μ ν κ : YoungDiagram} (hμ : μ ∈ S) (hne : ν ≠ κ)
    (hadd : ∀ τ, τ ∈ S ∧ Adds μ τ ↔ τ = ν ∨ τ = κ) : Nonempty (X μ ⊗ V ≅ X ν ⊞ X κ) := by
  obtain ⟨_, ⟨e⟩⟩ := h.tensor μ hμ
  let i : {ν : YoungDiagram // ν ∈ S ∧ μ ≤ ν ∧ ν.card = μ.card + 1} :=
    ⟨ν, (hadd ν).2 (.inl rfl)⟩
  let j : {ν : YoungDiagram // ν ∈ S ∧ μ ≤ ν ∧ ν.card = μ.card + 1} :=
    ⟨κ, (hadd κ).2 (.inr rfl)⟩
  have hij : i ≠ j := fun h => hne (congrArg Subtype.val h)
  let Y := fun ν : {ν : YoungDiagram // ν ∈ S ∧ μ ≤ ν ∧ ν.card = μ.card + 1} => X ν
  let f : ⨁ Y ⟶ X ν ⊞ X κ := biprod.lift (biproduct.π Y i) (biproduct.π Y j)
  let g : X ν ⊞ X κ ⟶ ⨁ Y := biprod.desc (biproduct.ι Y i) (biproduct.ι Y j)
  have hi : biproduct.ι Y i ≫ f = biprod.inl := biprod.hom_ext _ _
    (by rw [Category.assoc, biprod.lift_fst, biprod.inl_fst]; exact biproduct.ι_π_self Y i)
    (by rw [Category.assoc, biprod.lift_snd, biprod.inl_snd]; exact biproduct.ι_π_ne Y hij)
  have hj : biproduct.ι Y j ≫ f = biprod.inr := biprod.hom_ext _ _
    (by rw [Category.assoc, biprod.lift_fst, biprod.inr_fst]; exact biproduct.ι_π_ne Y hij.symm)
    (by rw [Category.assoc, biprod.lift_snd, biprod.inr_snd]; exact biproduct.ι_π_self Y j)
  refine ⟨e ≪≫ ⟨f, g, biproduct.hom_ext' _ _ fun l => ?_, biprod.hom_ext' _ _ ?_ ?_⟩⟩
  · obtain hl | hl := (hadd l.1).1 l.2
    · obtain rfl : l = i := Subtype.ext hl
      rw [reassoc_of% hi, biprod.inl_desc, Category.comp_id]
    · obtain rfl : l = j := Subtype.ext hl
      rw [reassoc_of% hj, biprod.inr_desc, Category.comp_id]
  · rw [biprod.inl_desc_assoc, hi, Category.comp_id]
  · rw [biprod.inr_desc_assoc, hj, Category.comp_id]

/-- The tensor square of `V` is the direct sum of the objects of the column and of the row with two
boxes. -/
theorem nonempty_iso_two_boxes [HasBinaryBiproducts C] (h : IsPieriLabelling S V X)
    (h₁ : column 1 ∈ S) (hc : column 2 ∈ S) (hr : (column 2).transpose ∈ S) :
    Nonempty (V ⊗ V ≅ X (column 2) ⊞ X (column 2).transpose) := by
  have hle {μ : YoungDiagram} (hμ : μ.card = 2) : Adds (column 1) μ := by
    obtain ⟨ν, hν⟩ := exists_adds (ν := μ) (by omega)
    have h1 := hν.2
    rwa [eq_column_of_card_one (μ := ν) (by omega)] at hν
  have hne : column 2 ≠ (column 2).transpose := fun e => by
    have h1 : (1, 0) ∈ (column 2).transpose := e ▸ mem_column.2 ⟨one_lt_two, rfl⟩
    exact absurd (mem_column.1 (YoungDiagram.mem_transpose.1 h1)).2 one_ne_zero
  refine ⟨whiskerRightIso (nonempty_iso_box h h₁).some.symm V ≪≫
    (nonempty_iso_biprod h h₁ hne fun τ => ⟨fun hτ => ?_, ?_⟩).some⟩
  · exact eq_column_or_of_card_two (by rw [hτ.2.2, card_column])
  · rintro (rfl | rfl)
    · exact ⟨hc, hle (card_column 2)⟩
    · exact ⟨hr, hle ((card_transpose _).trans (card_column 2))⟩

end General

/-- **Quantum `SL_n`.**  For generic `q²` the simple comodules in the tensor powers of the vector
comodule, labelled by the diagrams with at most `n` rows, obey the Pieri rule. -/
theorem vectorComodule {k : Type*} [Field k] {q : kˣ} (n : ℕ)
    (hq : HeckeAlgebraB.Seminormal.IsGeneric ((q : k) ^ 2)) :
    IsPieriLabelling {μ | μ.colLen 0 ≤ n} (QuantumGroup.OqSL.vectorComodule q n)
      fun μ => OqSL.tableauSummand n hq rfl μ.rowReadingTableau :=
  OqSL.isPieriLabelling_tableauSummand n hq

section Preadditive

variable {C : Type*} [Category C] [Preadditive C] [HasKernels C] [MonoidalCategory C]
  {S : Set YoungDiagram} {V : C} {X : YoungDiagram → C}

/-- If two labels arise from `μ` by adding one box, then the tensor product of the object of `μ`
with `V` is not simple. -/
theorem not_simple_tensor (h : IsPieriLabelling S V X) {μ ν κ : YoungDiagram} (hμ : μ ∈ S)
    (hν : ν ∈ S) (hκ : κ ∈ S) (hμν : Adds μ ν) (hμκ : Adds μ κ) (hne : ν ≠ κ) :
    ¬ Simple (X μ ⊗ V) := by
  intro hs
  obtain ⟨_, ⟨e⟩⟩ := h.tensor μ hμ
  have := h.simple ν hν
  have := isIso_of_hom_simple (ι_comp_ne_zero e.symm (j := ⟨ν, hν, hμν⟩) this)
  refine comp_π_ne_zero e.symm (j := ⟨κ, hκ, hμκ⟩) (h.simple κ hκ) ?_
  rw [← cancel_epi (biproduct.ι _ (⟨ν, hν, hμν⟩ : {ν : YoungDiagram // ν ∈ S ∧ μ ≤ ν ∧
    ν.card = μ.card + 1}) ≫ e.symm.hom), Category.assoc, e.symm.hom_inv_id_assoc, comp_zero]
  exact biproduct.ι_π_ne _ fun e => hne (congrArg Subtype.val e)

end Preadditive

end Published5.PieriLabellingSanity
