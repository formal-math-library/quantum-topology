import Canon.PrTensor.Presentation.Proofs.Model4.Product.MidSwap
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Functors of pairs braided componentwise, composed with braided functors

A monoidal functor of pairs that is braided for the componentwise braiding stays so when braided
functors are composed on either side. This moves products of
braided tensor categories to codes.

* `BraidedDualizability.BrTensModel.isProdBraided_prod_comp`: composition on both sides.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

namespace BraidedDualizability.BrTensModel

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [BraidedCategory A]
  {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B] [BraidedCategory B]
  {A' : Type u₃} [Category.{v₃} A'] [MonoidalCategory A'] [BraidedCategory A']
  {B' : Type u₄} [Category.{v₄} B'] [MonoidalCategory B'] [BraidedCategory B']
  {E : Type u₅} [Category.{v₅} E] [MonoidalCategory E] [BraidedCategory E]
  {E' : Type u₆} [Category.{v₆} E'] [MonoidalCategory E'] [BraidedCategory E']

/-- A braided functor after a functor of pairs that is braided componentwise. -/
theorem isProdBraided_comp (T : A × B ⥤ E) [T.Monoidal] (hT : TensorCat.IsProdBraided T)
    (H : E ⥤ E') [H.Braided] : TensorCat.IsProdBraided (T ⋙ H) := by
  intro X X' Y Y'
  simp only [Functor.LaxMonoidal.comp_μ, Category.assoc, Functor.comp_map]
  erw [← H.map_comp, hT X X' Y Y', H.map_comp]
  exact (reassoc_of% Functor.LaxBraided.braided (F := H) (T.obj (X, Y)) (T.obj (X', Y')))
    (H.map (μ T (X', Y') (X, Y)))

/-- A functor of pairs that is braided componentwise after two braided functors. -/
theorem isProdBraided_prod_comp (G : A ⥤ A') [G.Braided] (G' : B ⥤ B') [G'.Braided]
    (T : A' × B' ⥤ E) [T.Monoidal] (hT : TensorCat.IsProdBraided T) :
    TensorCat.IsProdBraided (G.prod G' ⋙ T) := by
  intro X X' Y Y'
  have hn := hT (G.obj X) (G.obj X') (G'.obj Y) (G'.obj Y')
  simp only [Functor.LaxMonoidal.comp_μ, Category.assoc, Functor.comp_map]
  erw [← T.map_comp]
  have hb : (μ (G.prod G') (X, Y) (X', Y') ≫
        (G.prod G').map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom)) =
      (Prod.mkHom (β_ (G.obj X) (G.obj X')).hom (β_ (G'.obj Y) (G'.obj Y')).hom) ≫
        μ (G.prod G') (X', Y') (X, Y) :=
    Prod.ext (Functor.LaxBraided.braided (F := G) X X')
      (Functor.LaxBraided.braided (F := G') Y Y')
  erw [hb, T.map_comp, reassoc_of% hn]
  rfl

end BraidedDualizability.BrTensModel
