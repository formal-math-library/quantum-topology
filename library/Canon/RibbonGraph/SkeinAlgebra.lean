/-
The skein algebra of an oriented surface, after Cooke, Excision of skein categories and
factorisation homology, Definition 3.28.
-/
import Canon.RibbonGraph.Skein
import Canon.Lemmas.RibbonGraph.Surface.Empty
import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# The skein algebra of an oriented surface

Let `C` be a linear ribbon category. The skein category of an oriented surface has a
distinguished object, the empty set of points of the surface. The skein algebra of the surface
is the algebra of the endomorphisms of this object in the skein category: its elements are the
classes of the linear combinations of closed `C`-coloured ribbon diagrams over the surface, and
the product is the composition, which stacks one diagram over the other.

## Main definitions

* `RibbonGraphB.SkeinAlgebra`: the skein algebra of an oriented surface, an algebra over the
  ring of coefficients.
* `RibbonGraphB.SkeinAlgebra.mk`: the element of the skein algebra given by a closed diagram.
-/

open CategoryTheory MonoidalCategory TopologicalSpace
open scoped ContDiff Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

/-- The skein algebra of the surface `U`, an open subset of the oriented surface `M`, with
coefficients in the `k`-linear ribbon category `C` with twist `θ`.

It is the algebra over `k` of all endomorphisms of the empty set, the object of the skein
category `RibbonGraphB.SkeinCat` of `U` that has no point: its elements are these
endomorphisms, its sum and its multiples by elements of `k` are those of the morphisms of the
skein category, and its product is the composition of morphisms. In the Cauchy completion of the
skein category the empty set has the same algebra of endomorphisms, the skein category being a
full subcategory of it.

See more: cooke-excision-skein-categories p.36
See more: cooke-excision-skein-categories p.36
Convention: an algebra over `k` in Mathlib's bundled form; the product `x * y` is `y` followed by `x`, the diagrams of `x` over those of `y`, as for endomorphisms in Mathlib; the surface has no boundary, surfaces with boundary entering by their interiors; `C` is a linear ribbon category as for skein categories. -/
def SkeinAlgebra {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
    [IsOrientedAtlas M] [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k]
    [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (U : Opens M) :
    AlgCat k :=
  AlgCat.of k (End (SkeinCat.obj k θ (SurfaceBoundary.empty U C)))

namespace SkeinAlgebra

/-- The element of the skein algebra given by a closed diagram, a diagram over the surface from
the empty set to itself. -/
def mk {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
    [IsOrientedAtlas M] [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k]
    [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) {U : Opens M}
    (T : SurfaceDiagram U (SurfaceBoundary.empty U C) (SurfaceBoundary.empty U C)) :
    SkeinAlgebra k θ U :=
  SkeinCat.homMk k θ T

end SkeinAlgebra

end RibbonGraphB

end
