/-
Tests for the trivial square-zero extension of a braided tensor category.
-/
import Canon.Published3.TensorCat.SquareZeroExtension
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tests for the trivial square-zero extension

* The dimensions of pairs of vector spaces multiply as dual numbers, so the extension of the
  category of vector spaces categorifies the square-zero extension of a ring.
* The kernel of the augmentation has square zero, and over a field it is not zero.
* The inclusion is a section of the augmentation and is adjoint to it on both sides.
* The augmentation carries the braiding of the extension to that of the given category, and the
  extension is symmetric exactly when the category is.
-/

namespace Published3.SquareZeroExtensionSanity

universe v u

open CategoryTheory Limits MonoidalCategory ZeroObject PrTensor
open Links.BiproductWhisker Links.PresentableBiproducts Links.SquareZero

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C] [HasZeroObject C]
  [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]

/-- The inclusion is a section of the augmentation. -/
theorem inclusion_comp_augmentation :
    (squareZeroInclusion C).toFunctor ⋙ (squareZeroAugmentation C).toFunctor = 𝟭 C :=
  rfl

/-- The inclusion is left adjoint to the augmentation. -/
theorem nonempty_inclusion_adj_augmentation :
    Nonempty ((squareZeroInclusion C).toFunctor ⊣ (squareZeroAugmentation C).toFunctor) :=
  ⟨{ unit := 𝟙 _
     counit :=
      { app := fun X => (𝟙 X.1, 0)
        naturality := fun _ _ _ => SquareZeroExtension.hom_ext
          ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((isZero_zero C).eq_of_src _ _) }
     left_triangle_components := fun _ => SquareZeroExtension.hom_ext (Category.comp_id _)
      ((isZero_zero C).eq_of_src _ _)
     right_triangle_components := fun _ => Category.comp_id _ }⟩

/-- The inclusion is right adjoint to the augmentation. -/
theorem nonempty_augmentation_adj_inclusion :
    Nonempty ((squareZeroAugmentation C).toFunctor ⊣ (squareZeroInclusion C).toFunctor) :=
  ⟨{ unit :=
      { app := fun X => (𝟙 X.1, 0)
        naturality := fun _ _ _ => SquareZeroExtension.hom_ext
          ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((isZero_zero C).eq_of_tgt _ _) }
     counit := 𝟙 _
     left_triangle_components := fun _ => Category.comp_id _
     right_triangle_components := fun _ => SquareZeroExtension.hom_ext (Category.comp_id _)
      ((isZero_zero C).eq_of_src _ _) }⟩

/-- The kernel of the augmentation has square zero. -/
theorem isZero_tensor_of_augmentation {X Y : SquareZeroExtension C}
    (hX : IsZero ((squareZeroAugmentation C).obj X))
    (hY : IsZero ((squareZeroAugmentation C).obj Y)) : IsZero (X ⊗ Y) := by
  have h₁ : IsZero (X ⊗ Y).1 := isZero_tensor_left hX Y.1
  have h₂ : IsZero (X ⊗ Y).2 := (biprod_isZero_iff _ _).2
    ⟨isZero_tensor_left hX Y.2, isZero_tensor_right hY X.2⟩
  rw [IsZero.iff_id_eq_zero]
  exact SquareZeroExtension.hom_ext (h₁.eq_of_src _ _) (h₂.eq_of_src _ _)

end General

section Vect

variable (k : Type u) [Field k]

/-- The dimensions of pairs of vector spaces multiply as dual numbers. -/
theorem finrank_tensor (X Y : SquareZeroExtension (ModuleCat.{u} k)) [Module.Finite k X.1]
    [Module.Finite k X.2] [Module.Finite k Y.1] [Module.Finite k Y.2] :
    (TrivSqZeroExt.inl (Module.finrank k (X ⊗ Y).1) +
        TrivSqZeroExt.inr (Module.finrank k (X ⊗ Y).2) : DualNumber ℕ) =
      (TrivSqZeroExt.inl (Module.finrank k X.1) + TrivSqZeroExt.inr (Module.finrank k X.2)) *
        (TrivSqZeroExt.inl (Module.finrank k Y.1) +
          TrivSqZeroExt.inr (Module.finrank k Y.2)) := by
  have h₁ : Module.finrank k (X ⊗ Y).1 = Module.finrank k X.1 * Module.finrank k Y.1 :=
    Module.finrank_tensorProduct
  have h₂ : Module.finrank k (X ⊗ Y).2 =
      Module.finrank k X.1 * Module.finrank k Y.2 +
        Module.finrank k X.2 * Module.finrank k Y.1 := by
    have : Module.Finite k (X.1 ⊗ Y.2 : ModuleCat k) :=
      inferInstanceAs (Module.Finite k (TensorProduct k X.1 Y.2))
    have : Module.Finite k (X.2 ⊗ Y.1 : ModuleCat k) :=
      inferInstanceAs (Module.Finite k (TensorProduct k X.2 Y.1))
    exact (ModuleCat.biprodIsoProd (X.1 ⊗ Y.2) (X.2 ⊗ Y.1)).toLinearEquiv.finrank_eq.trans
      (Module.finrank_prod.trans
        (congrArg₂ _ Module.finrank_tensorProduct Module.finrank_tensorProduct))
  rw [h₁, h₂]
  ext <;> simp [mul_comm]

/-- The kernel of the augmentation is not zero: the extension of the category of vector spaces has
a nonzero object whose tensor square is zero. -/
theorem exists_isZero_tensor_self :
    ∃ X : (squareZeroExtension (BrTensCat.vect k)).carrier, ¬ IsZero X ∧ IsZero (X ⊗ X) := by
  refine ⟨((0 : ModuleCat k), ModuleCat.of k k), fun h => ?_,
    isZero_tensor_of_augmentation (isZero_zero (ModuleCat k)) (isZero_zero (ModuleCat k))⟩
  have h' : 𝟙 (ModuleCat.of k k) = 0 := congrArg Prod.snd (h.eq_of_src (𝟙 _)
    ((0 : (0 : ModuleCat k) ⟶ 0), (0 : ModuleCat.of k k ⟶ ModuleCat.of k k)))
  exact one_ne_zero (congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k => f.hom (1 : k)) h')

end Vect

/-- The augmentation carries the braiding of the extension to the braiding of `X`. -/
theorem augmentation_map_braiding {k : Type u} [Field k] (X : BrTensCat k)
    (P Q : (squareZeroExtension X).carrier) :
    (squareZeroAugmentation X.carrier).map (β_ P Q).hom =
      (β_ ((squareZeroAugmentation X.carrier).obj P)
        ((squareZeroAugmentation X.carrier).obj Q)).hom :=
  rfl

/-- The extension is symmetric exactly when the braided category is. -/
theorem symmetric_iff {k : Type u} [Field k] (X : BrTensCat k) :
    (∀ P Q : (squareZeroExtension X).carrier, (β_ P Q).hom ≫ (β_ Q P).hom = 𝟙 (P ⊗ Q)) ↔
      ∀ a b : X.carrier, (β_ a b).hom ≫ (β_ b a).hom = 𝟙 (a ⊗ b) := by
  refine ⟨fun h a b => congrArg Prod.fst (h (a, 0) (b, 0)), fun h P Q =>
    SquareZeroExtension.hom_ext (h P.1 Q.1) ?_⟩
  change (braidingOne P.1 P.2 Q.1 Q.2).hom ≫ (braidingOne Q.1 Q.2 P.1 P.2).hom = 𝟙 _
  exact biprod.hom_ext' _ _ (by simp [reassoc_of% h]) (by simp [reassoc_of% h])

end Published3.SquareZeroExtensionSanity
