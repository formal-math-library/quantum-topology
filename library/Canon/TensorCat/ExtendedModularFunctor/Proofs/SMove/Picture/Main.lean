/-
The picture of the S-move.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.ArcLegs
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.HalfColegs
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.HalfLegs
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Value

/-!
# The picture of the S-move

The ribbons next to the two coupons and the two turning ribbons satisfy the conditions of the
slabs, so the picture of two linked solid tori is the image of a diagram of the slab whose value
is that of the loop between the coupons.

## Main results

* `BordismPresentation.ModularFunctor.exists_picture`: the picture.
-/

open scoped ContDiff
open Set CategoryTheory MonoidalCategory RibbonGraphB TensorCat
open DGGPR.Spanning (coneSlab)
open Metric (sphere)

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type 1} [Category.{0} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The picture of the S-move**: two linked solid tori with their coupons are shown by one
diagram of the slab with the value of the loop. -/
theorem exists_picture (hθ : TensorCat.IsRibbon θ)
    {V A A' U U' : C} {B B' : Boundary C} {Da : Diagram (Boundary.empty : Boundary C) B}
    {Db : Diagram B' (Boundary.empty : Boundary C)}
    (u : 𝟙_ C ⟶ tensorWord [V, A, A']) (f : A' ⟶ Aᘁ) (g : Uᘁ ⟶ U')
    (φ : tensorWord [V, U, U'] ⟶ 𝟙_ C)
    (hDa : Da.figure = (ballExpr
      (RibbonDiagramB.coupon FreeMonoidalCategory.unit (wordRow [V, A, A']) u)
      (RibbonDiagramB.id (wordRow [V, A, A']))).figure)
    (hDb : Db.figure =
      (RibbonDiagramB.coupon (wordRow [V, U, U']) FreeMonoidalCategory.unit φ).figure) :
    ∃ χ : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ContMDiffOn (modelWithCornersSelf ℝ (ℝ × ℝ × ℝ))
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) ∞ χ coneSlab ∧ InjOn χ coneSlab ∧
      (∀ x ∈ coneSlab, (Manifold.Orientation.ofModel (modelWithCornersSelf ℝ (ℝ × ℝ × ℝ))
        spaceOrientation).PreservesAt (Manifold.sphereOrientation 3) χ x) ∧
      ∃ H : Diagram (Boundary.empty : Boundary C) Boundary.empty,
        Figure.image (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) χ H.figure =
          hopfFigure holeMotion turnedMotion Da Db V
            ((RibbonDiagramB.coupon (.of (A', true)) (.of (A, false)) f).comp
              (RibbonDiagramB.id _))
            ((RibbonDiagramB.id _).comp
              (RibbonDiagramB.coupon (.of (U, false)) (.of (U', true)) g)) ∧
        ∃ (hA : (Boundary.empty : Boundary C).IsCentred)
          (e : (Boundary.empty : Boundary C).evalObj ≅ 𝟙_ C),
          H.presentedVal hθ hA hA = e.hom ≫
            (u ≫ V ◁ A ◁ (f ▷ 𝟙_ C) ≫ loopWord θ V A U ≫ V ◁ U ◁ (g ▷ 𝟙_ C) ≫ φ) ≫ e.inv := by
  obtain ⟨b, xu, hd, -⟩ := exists_halfData_legs
  obtain ⟨a, xφ, hu, -⟩ := exists_isHalfData_colegs
  obtain ⟨cA, hA, hcap⟩ := exists_arcPiece_cap
  obtain ⟨cB, hB, hcup⟩ := exists_arcPiece_cup
  exact exists_picture_of_pieces hθ hd hu hcap hcup (fun i => lt_trans (by norm_num) (hA i).1)
    (fun i => lt_trans (hB i).2 (by norm_num)) u f g φ hDa hDb

end BordismPresentation.ModularFunctor

end
