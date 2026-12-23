import Canon.PrTensor.Presentation.Proofs.Duals.SquareZero.Monoidal

/-!
# The augmentation and the two inclusions of a square-zero extension

The part of degree zero is a braided functor, and so is the inclusion in degree zero. An object
concentrated in degree one is the product of one in degree zero with the unit moved to degree one;
two such objects multiply to zero.

## Main results

* `SquareZero.degZeroMonoidal`, `SquareZero.inZeroMonoidal` and their braided forms.
* `SquareZero.inOneIso`, `SquareZero.tensorInOneIso`, `SquareZero.isZero_inOne_tensor_inOne`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open ZeroObject

namespace BraidedDualizability.BrTensModel.Duals

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasBinaryBiproducts C] [HasZeroObject C]

namespace SquareZero

omit [MonoidalCategory C] [MonoidalPreadditive C] [HasBinaryBiproducts C] [HasZeroObject C] in
/-- A pair of zero objects is zero. -/
theorem isZero_of_degrees {z : SquareZero C} (h₀ : IsZero z.zero') (h₁ : IsZero z.one') :
    IsZero z :=
  (IsZero.iff_id_eq_zero z).2 (hom_ext (h₀.eq_of_src _ _) (h₁.eq_of_src _ _))

omit [HasBinaryBiproducts C] in
/-- A tensor product with zero on the left is zero. -/
theorem isZero_zero_tensor (Y : C) : IsZero ((0 : C) ⊗ Y) :=
  (IsZero.iff_id_eq_zero _).2 (zero_tensor_eq_zero _)

omit [HasBinaryBiproducts C] in
/-- A tensor product with zero on the right is zero. -/
theorem isZero_tensor_zero (Y : C) : IsZero (Y ⊗ (0 : C)) :=
  (IsZero.iff_id_eq_zero _).2 (tensor_zero_eq_zero _)

omit [MonoidalCategory C] [MonoidalPreadditive C] [HasZeroObject C] in
/-- A sum of zero objects is zero. -/
theorem isZero_biprod {A B : C} (hA : IsZero A) (hB : IsZero B) : IsZero (A ⊞ B) :=
  (IsZero.iff_id_eq_zero _).2 (biprod.hom_ext' _ _ (hA.eq_of_src _ _) (hB.eq_of_src _ _))

/-- The part of degree zero is monoidal. -/
instance degZeroMonoidal : (degZero C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun a b c ↦ by
        change 𝟙 (a.zero' ⊗ b.zero') ▷ c.zero' ≫ 𝟙 ((a.zero' ⊗ b.zero') ⊗ c.zero') ≫
          (α_ a.zero' b.zero' c.zero').hom = (α_ a.zero' b.zero' c.zero').hom ≫
            a.zero' ◁ 𝟙 (b.zero' ⊗ c.zero') ≫ 𝟙 (a.zero' ⊗ b.zero' ⊗ c.zero')
        simp
      left_unitality := fun a ↦ by
        change (λ_ a.zero').hom = 𝟙 (𝟙_ C) ▷ a.zero' ≫ 𝟙 (𝟙_ C ⊗ a.zero') ≫ (λ_ a.zero').hom
        simp
      right_unitality := fun a ↦ by
        change (ρ_ a.zero').hom = a.zero' ◁ 𝟙 (𝟙_ C) ≫ 𝟙 (a.zero' ⊗ 𝟙_ C) ≫ (ρ_ a.zero').hom
        simp }

/-- The comparison of tensor products in degree zero with the inclusion. -/
def inZeroμIso (a b : C) : (inZero C).obj a ⊗ (inZero C).obj b ≅ (inZero C).obj (a ⊗ b) :=
  isoMk (Iso.refl _)
    ((isZero_biprod (isZero_tensor_zero a) (isZero_zero_tensor b)).iso (isZero_zero C))

/-- The inclusion in degree zero is monoidal. -/
instance inZeroMonoidal : (inZero C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := inZeroμIso
      μIso_hom_natural_left := fun _ _ ↦
        hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((isZero_zero C).eq_of_tgt _ _)
      μIso_hom_natural_right := fun _ _ ↦
        hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((isZero_zero C).eq_of_tgt _ _)
      associativity := fun a b c ↦ by
        refine hom_ext ?_ ((isZero_zero C).eq_of_tgt _ _)
        change 𝟙 (a ⊗ b) ▷ c ≫ 𝟙 ((a ⊗ b) ⊗ c) ≫ (α_ a b c).hom =
          (α_ a b c).hom ≫ a ◁ 𝟙 (b ⊗ c) ≫ 𝟙 (a ⊗ b ⊗ c)
        simp
      left_unitality := fun a ↦ by
        refine hom_ext ?_ ((isZero_zero C).eq_of_tgt _ _)
        change (λ_ a).hom = 𝟙 (𝟙_ C) ▷ a ≫ 𝟙 (𝟙_ C ⊗ a) ≫ (λ_ a).hom
        simp
      right_unitality := fun a ↦ by
        refine hom_ext ?_ ((isZero_zero C).eq_of_tgt _ _)
        change (ρ_ a).hom = a ◁ 𝟙 (𝟙_ C) ≫ 𝟙 (a ⊗ 𝟙_ C) ≫ (ρ_ a).hom
        simp }

/-- An object of degree one is the product of one of degree zero with the unit in degree one. -/
def inOneIso (x : C) : (inOne C).obj x ≅ (inZero C).obj x ⊗ (inOne C).obj (𝟙_ C) :=
  isoMk ((isZero_zero C).iso (isZero_tensor_zero x))
    ((ρ_ x).symm ≪≫ isoBiprodZero (isZero_zero_tensor _))

/-- Multiplying by the unit in degree one moves the part of degree zero to degree one. -/
def tensorInOneIso (z : SquareZero C) : z ⊗ (inOne C).obj (𝟙_ C) ≅ (inOne C).obj z.zero' :=
  isoMk ((isZero_tensor_zero z.zero').iso (isZero_zero C))
    ((isoBiprodZero (isZero_tensor_zero z.one')).symm ≪≫ ρ_ z.zero')

/-- Two objects of degree one multiply to zero. -/
theorem isZero_inOne_tensor_inOne (x y : C) : IsZero ((inOne C).obj x ⊗ (inOne C).obj y) :=
  isZero_of_degrees (isZero_zero_tensor _)
    (isZero_biprod (isZero_zero_tensor _) (isZero_tensor_zero _))

variable [BraidedCategory C]

/-- The part of degree zero is braided. -/
instance degZeroBraided : (degZero C).Braided where
  braided a b := by
    change 𝟙 (a.zero' ⊗ b.zero') ≫ (β_ a.zero' b.zero').hom =
      (β_ a.zero' b.zero').hom ≫ 𝟙 (b.zero' ⊗ a.zero')
    simp

/-- The inclusion in degree zero is braided. -/
instance inZeroBraided : (inZero C).Braided where
  braided _ _ := hom_ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((isZero_zero C).eq_of_tgt _ _)

end SquareZero

end BraidedDualizability.BrTensModel.Duals

end
