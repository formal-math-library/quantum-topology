/-
Tests for the bicategories of morphisms of a dicategory object.
-/
import Canon.StatementNotions.Dicategory.HomBicategory
import Canon.Lemmas.StatementNotions.Dicategory.Weighted
import Canon.FieldTheoryResults.Dicategory.Sanity

/-!
# Tests for the bicategories of morphisms

A braided monoidal category, as a dicategory object with one 0-cell and one 1-cell, gives back the
monoidal category as a bicategory with one object. Among weighted arrows, the 1-morphisms go from
the first 0-cell to the second, the 2-morphisms from smaller to larger weights, and 2-morphisms with
different labels are not joined by 3-morphisms.
-/

noncomputable section

namespace StatementNotions.HomBicategorySanity

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.Dicategory.Sanity

/-! ### Braided monoidal categories -/

section Braided

variable (M : Type) [Category.{0} M] [MonoidalCategory M] [BraidedCategory M]

/-- The only 0-cell. -/
abbrev point : (braidedDicategory M).C₀.carrier := (⟨⟨⟩⟩ : Discrete PUnit)

/-- The only 1-morphism. -/
def loop : HomBicategory (braidedDicategory M) (point M) (point M) :=
  ⟨(⟨⟨⟩⟩ : Discrete PUnit), rfl, rfl⟩

variable {M}

/-- An object as a 2-morphism. -/
def ofObj (h : M) : loop M ⟶ loop M := ⟨h, rfl, rfl⟩

/-- A morphism as a 3-morphism. -/
def ofHom {h k : M} (f : h ⟶ k) : ofObj h ⟶ ofObj k :=
  ⟨f, BraidedDicategory.isEqToHom_point _, BraidedDicategory.isEqToHom_point _⟩

/-- **The 2-morphisms are the objects.** -/
theorem ofObj_bijective : Function.Bijective (ofObj (M := M)) :=
  ⟨fun _ _ e => congrArg Subtype.val e, fun f => ⟨f.1, rfl⟩⟩

/-- **The 3-morphisms are the morphisms.** -/
theorem ofHom_bijective (h k : M) : Function.Bijective (ofHom (h := h) (k := k)) :=
  ⟨fun _ _ e => congrArg Subtype.val e, fun f => ⟨f.1, rfl⟩⟩

/-- **Composition of 2-morphisms is the tensor product, composition of 3-morphisms that of the
category.** -/
theorem comp_ofObj (h k l : M) (f : h ⟶ k) (g : k ⟶ l) :
    ofObj h ≫ ofObj k = ofObj (MonoidalCategory.tensorObj h k) ∧
      ofHom f ≫ ofHom g = ofHom (f ≫ g) :=
  ⟨rfl, rfl⟩

/-- **A 3-morphism composed with a 2-morphism is its tensor product with an object.** -/
theorem whisker_ofHom {h k : M} (l : M) (f : h ⟶ k) :
    ofObj l ◁ ofHom f = ofHom (MonoidalCategory.whiskerLeft l f) ∧
      ofHom f ▷ ofObj l = ofHom (MonoidalCategory.whiskerRight f l) :=
  ⟨Subtype.ext (MonoidalCategory.id_tensorHom l f), Subtype.ext (MonoidalCategory.tensorHom_id f l)⟩

/-- **The associator is that of the monoidal category.** -/
theorem associator_ofObj (h k l : M) : (α_ (ofObj h) (ofObj k) (ofObj l)).hom =
    ofHom (MonoidalCategory.associator h k l).hom :=
  TwoCell.hom_ext (TwoCell.isEqUpTo_vassoc rfl rfl rfl)

/-- **The unitors are those of the monoidal category.** -/
theorem unitors_ofObj (h : M) :
    (λ_ (ofObj h)).hom = ofHom (MonoidalCategory.leftUnitor h).hom ∧
      (ρ_ (ofObj h)).hom = ofHom (MonoidalCategory.rightUnitor h).hom :=
  ⟨TwoCell.hom_ext (TwoCell.isEqUpTo_topId _), TwoCell.hom_ext (TwoCell.isEqUpTo_bottomId _)⟩

end Braided

/-! ### Weighted arrows -/

section Weighted

open Weighted

/-- A point. -/
abbrev pt (a : Bool) : Weighted.dicategory.C₀.carrier := (⟨a⟩ : Discrete Bool)

/-- A weight as a 1-morphism from `false` to `true`. -/
def weight (n : ℕ) : HomBicategory Weighted.dicategory (pt false) (pt true) :=
  ⟨(⟨false, true, n, Bool.false_le true⟩ : Discrete Arrow), rfl, rfl⟩

/-- **There are 1-morphisms from a point to a larger one only.** -/
theorem nonempty_iff (a b : Bool) :
    Nonempty (HomBicategory Weighted.dicategory (pt a) (pt b)) ↔ a ≤ b := by
  refine ⟨?_, fun h => ⟨(⟨a, b, 0, h⟩ : Discrete Arrow), rfl, rfl⟩⟩
  rintro ⟨⟨D⟩, ha, hb⟩
  exact (congrArg Discrete.as ha).symm.trans_le (D.le.trans_eq (congrArg Discrete.as hb))

/-- A labelled inequality of weights as a 2-morphism. -/
def labelled {n m : ℕ} (h : n ≤ m) (l : ℕ) : weight n ⟶ weight m :=
  ⟨(⟨⟨false, true, n, Bool.false_le true⟩, m, l, h⟩ : Discrete Cell), rfl, rfl⟩

/-- **There are 2-morphisms from a weight to a larger one only.** -/
theorem nonempty_hom_iff (n m : ℕ) : Nonempty (weight n ⟶ weight m) ↔ n ≤ m := by
  refine ⟨?_, fun h => ⟨labelled h 0⟩⟩
  rintro ⟨⟨h⟩, hn, hm⟩
  exact (congrArg (fun D => D.as.weight) hn).symm.trans_le
    (h.le.trans_eq (congrArg (fun D => D.as.weight) hm))

/-- **Labels add.** -/
theorem comp_labelled {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) (l l' : ℕ) :
    labelled h l ≫ labelled h' l' = labelled (h.trans h') (l + l') := rfl

/-- **There are 3-morphisms between 2-morphisms with the same label only.** -/
theorem nonempty_labelled_iff {n m : ℕ} (h : n ≤ m) (l l' : ℕ) :
    Nonempty (labelled h l ⟶ labelled h l') ↔ l = l' := by
  refine ⟨?_, fun e => e ▸ ⟨𝟙 _⟩⟩
  rintro ⟨f, -⟩
  exact congrArg Cell.label (Discrete.eq_of_hom f)

end Weighted

end StatementNotions.HomBicategorySanity

end
