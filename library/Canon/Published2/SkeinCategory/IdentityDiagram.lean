/-
The identity diagrams of the skein category of a surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.Verticals

/-!
# Identity diagrams of the skein category

In the category of coloured ribbon diagrams over a surface, and in its skein category, the identity
of a finite set of framed, coloured and directed points is the diagram of the vertical ribbons over
these points.

## Main definitions

* `Published2.SkeinCategory.IsIdentityDiagram`: a diagram consists of vertical ribbons.
* `Published2.SkeinCategory.identityDiagram`: the diagram of the vertical ribbons over an object.
-/

open CategoryTheory TopologicalSpace RibbonGraphB
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace Published2.SkeinCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {U : Opens M}

/-- The coloured ribbon diagram `E` over the surface `U`, from the object `X` to itself, is an
**identity diagram**: it has no coupon and consists of one vertical ribbon over each of the framed,
coloured and directed points of `X`. Such a ribbon stays over its point from the bottom to the top,
it has the colour of the point, and it is directed upwards when the direction of the point is `+`
and downwards when it is `-`. At every height it is framed by a positive multiple of the framing
vector of the point, up to adding a vertical vector.

See more: cooke-excision-skein-categories p.5 -/
def IsIdentityDiagram {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (E : SurfaceDiagram U X X) : Prop :=
  E.IsVertical

/-- The **identity diagram** of the object `X` of the skein category of the surface `U`: the diagram
with one ribbon over each of the framed, coloured and directed points of `X`, at the height `s` for
the parameter `s`, framed by the framing vector of the point, of its colour and direction.

See more: cooke-excision-skein-categories p.5 -/
def identityDiagram (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) : SurfaceDiagram U X X :=
  SurfaceDiagram.verticals X

end Published2.SkeinCategory
