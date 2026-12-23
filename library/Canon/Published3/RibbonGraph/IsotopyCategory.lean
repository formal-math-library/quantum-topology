/-
The category of isotopy classes of coloured ribbon graphs over an oriented surface, after Cooke,
Excision of skein categories and factorisation homology, Definitions 1.3 to 1.5.
-/
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Data
import Canon.RibbonGraph.Skein

/-!
# The category of isotopy classes of ribbon graphs over a surface

Coloured ribbon graphs in `S × [0, 1]`, for an oriented surface `S`, are composed by stacking: the
top of the lower graph is the bottom of the upper one, and the stack is retracted to `S × [0, 1]`
again.  On isotopy classes this is the composition of a category.  An isotopy may slide the ribbons
along the bases of the coupons that they are attached to.  The linear combinations of isotopy
classes over a ring `k` form the category `CategoryTheory.Free k (Published3.RibbonIsotopyCat U C)`.

## Main definitions

* `Published3.RibbonIsotopyCat U C`: the category of isotopy classes of `C`-coloured ribbon graphs
  over the surface `U`.
* `Published3.RibbonIsotopyCat.of X`, `Published3.RibbonIsotopyCat.mk F`: the objects and the
  morphisms, given by a set of points and by a ribbon graph.
-/

open CategoryTheory TopologicalSpace RibbonGraphB
open FurtherNotions.RibbonGraphB.SurfaceDiagram (IsDeformationStep)
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace Published3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M]

/-- The relations of the category of isotopy classes of ribbon graphs over `U`, between finite
composable sequences of ribbon graphs: two isotopic graphs are related, a graph followed by another
is related to each of their stacks, and vertical ribbons are related to the empty sequence.

Graphs with the same bottom and top are isotopic when a motion of space carries the one onto the
other (`RibbonGraphB.SurfaceDiagram.Isomorphic`) or when a smooth family of ribbon graphs with this
bottom and top joins them (`IsDeformationStep`), in which ribbons may slide along coupons. -/
def ribbonIsotopyRel (U : Opens M) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : HomRel (Paths (DiagramQuiver U C)) :=
  stackRel (V := DiagramQuiver U C)
    (fun F G => SurfaceDiagram.Isomorphic F G ∨ IsDeformationStep F G)
    (fun F G H => SurfaceDiagram.IsStack F G H) fun E => SurfaceDiagram.IsVertical E

/-- The **category of isotopy classes of coloured ribbon graphs** over the oriented surface `U`.

An object is a finite set of framed points of `U` at distinct positions, each with a colour, an
object of `C`, and a direction.  A morphism from `X` to `Y` is the class of a `C`-coloured ribbon
graph in `U × [0, 1]` with bottom `X` and top `Y`, up to isotopies with fixed bottom and top.  They
carry ribbons to ribbons and coupons to coupons, with their directions and colours, and may slide
the ribbons along the bases of the coupons.  The composite of the classes of `F` and `G` is the
class of the graph that is obtained by stacking `G` on top of `F` and retracting to `U × [0, 1]`.
The identity of `X` is the class of the vertical ribbons over the points of `X`.

See more: bbc-spin-modular-categories p.12
See more: cooke-excision-skein-categories p.5
Convention: isotopy classes, without linear combinations; every morphism is the class of one graph; `f ≫ g` is `g ∘ f`; the surface is an open subset `U` of an oriented surface `M` without boundary, `U = ⊤` giving `M`; the colours need only form a monoidal category with right duals. -/
abbrev RibbonIsotopyCat (U : Opens M) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] :=
  Quotient (ribbonIsotopyRel U C)

namespace RibbonIsotopyCat

variable {U : Opens M} {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A finite set of framed, coloured and directed points of `U` as an object of the category. -/
def of (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) : RibbonIsotopyCat U C :=
  (Quotient.functor (ribbonIsotopyRel U C)).obj ((Paths.of (DiagramQuiver U C)).obj X)

/-- The morphism that the ribbon graph `F` gives: its isotopy class. -/
def mk {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (F : SurfaceDiagram U X Y) : of X ⟶ of Y :=
  (Quotient.functor (ribbonIsotopyRel U C)).map ((Paths.of (DiagramQuiver U C)).map F)

end RibbonIsotopyCat

end Published3
