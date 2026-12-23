/-
The insertion of a coupon coloured by an identity in a ribbon of a coloured ribbon graph.
-/
import Canon.RibbonGraph.Diagram

/-!
# Stabilization of coloured ribbon graphs

A coloured ribbon graph is stabilized by inserting a coupon in a ribbon.  The coupon is coloured by
an identity morphism, so that its insertion does not change the value of the ribbon graph in a
ribbon category.

## Main definition

* `Published2.RibbonStabilization.IsStabilization D D'`: the ribbon graph `D'` is a stabilization
  of `D`.
-/

open CategoryTheory RibbonGraphB Set

namespace Published2.RibbonStabilization

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coloured ribbon graph `D'` in the cube is a **stabilization** of `D`: it is `D` with a
small coupon `c`, coloured by an identity morphism, inserted in the middle of a ribbon.

The square of `c` meets the ribbons of `D` in a straight line from its bottom base to its top base,
where their normals are on its front side.  The inner points of this line are taken out of the
ribbon, and the two ends that are left are attached to the bases of `c`.  All other ribbons and
coupons are kept, with their colours.

See more: turaev-virelizier-3-dimensional-homotopy p.13
Convention: the ribbon is straight on the small coupon, in the coordinates of its square, and runs over it in either direction; it may be an annulus. -/
def IsStabilization {A B : Boundary C} (D D' : Diagram A B) : Prop :=
  ∃ (c : Fin D'.graph.coupons) (X : C) (x₀ x₁ : ℝ),
    {q ∈ unitSquare | ∃ z ∈ D.strandFigure, z.1 = D'.plaque c q} = segment ℝ (x₀, 0) (x₁, 1) ∧
    (∀ z ∈ D.strandFigure, ∀ q ∈ unitSquare, z.1 = D'.plaque c q →
      0 < det3 (fderiv ℝ (D'.plaque c) q (1, 0)) (fderiv ℝ (D'.plaque c) q (0, 1)) z.2.2.1) ∧
    D'.strandFigure =
      {z ∈ D.strandFigure | z.1 ∉ D'.plaque c '' openSegment ℝ (x₀, 0) (x₁, 1)} ∧
    D'.couponFigure =
      insert (unitSquare.domRestrict (D'.plaque c), Arrow.mk (𝟙 X)) D.couponFigure

end Published2.RibbonStabilization
