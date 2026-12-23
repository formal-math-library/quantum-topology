import Canon.RibbonGraph.Diagram

/-!
# Elementary ribbon graphs

A coloured ribbon diagram over the square is an elementary ribbon graph when it is made of one
coupon and of straight vertical ribbons attached to the bases of the coupon: the ribbons on the
bottom base come from the bottom face of the cube, those on the top base go to its top face.
The evaluation of coloured ribbon diagrams is fixed by its values on such graphs, which are the
colours of their coupons.

## Main definitions

* `RibbonGraphB.Diagram.IsElementaryGraph`: a diagram over the square is the elementary ribbon
  graph of its coupon.
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The ribbon diagram `D` over the square is the elementary ribbon graph of its coupon `c`: it
is made of the coupon `c` and of straight vertical ribbons attached to the bases of `c`, and of
nothing else. Every ribbon has one base on a base of the coupon and its other base on the face of
the cube on that side: the ribbons on the bottom base of `c` end on the bottom face, those on the
top base on the top face. The coupon and the ribbons lie in one plane of constant first
coordinate, every ribbon is a vertical segment in it, and the ribbons are framed by the first
coordinate direction: they are flat bands in the plane of the coupon, seen from their front side,
without twists. The number of ribbons on each base and their directions are not restricted.

See more: cooke-excision-skein-categories p.6
Convention: the elementary ribbon graph of the theorem of Turaev cited in the source's Proposition 1.8: one coupon with straight vertical untwisted bands on its bases, any number of them and of any directions, in a plane of constant first coordinate seen from large first coordinate. -/
def Diagram.IsElementaryGraph (D : Diagram A B) (c : Fin D.graph.coupons) : Prop :=
  D.graph.coupons = 1 ∧
    (∀ r : Fin D.graph.ribbons, ∃ e top, (r, e) ∈ D.graph.legs c top ∧
      (D.strand r (level !e)).2.2 = level top) ∧
    ∃ x₀ : ℝ, (∀ r : Fin D.graph.ribbons, ∃ y : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
        (D.strand r s).1 = x₀ ∧ (D.strand r s).2.1 = y ∧ D.framing r s = (1, 0, 0)) ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (D.plaque c q).1 = x₀

end RibbonGraphB
