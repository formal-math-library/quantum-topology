/-
Disjoint unions of coloured ribbon diagrams over a surface, after Cooke, Excision of skein
categories and factorisation homology, Section 1.4.
-/
import Canon.RibbonGraph.Surface.Diagram

/-!
# Disjoint unions of ribbon diagrams over a surface

Two ribbon diagrams over one surface that have no point in common are together one ribbon diagram.
It leads from the union of their bottoms to the union of their tops.

## Main definitions

* `Published5.IsRibbonUnion`: a ribbon diagram is the disjoint union of two others.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace RibbonGraphB
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace Published5

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B A' B' X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The coloured ribbon diagram `H` over the surface `U` is **the disjoint union** of the diagrams
`F`, from the object `A` to the object `B`, and `G`, from `A'` to `B'`: these two have no point in
common, `H` leads from the union of the points of `A` and `A'` to the union of the points of `B` and
`B'`, and its ribbons and coupons are those of `F` together with those of `G`.

See more: haioun-wrt-boundary-crane-yetter p.23
See more: cooke-excision-skein-categories p.13
See more: cooke-excision-skein-categories p.12
Convention: both diagrams lie over one surface `U`, an open subset of an oriented surface, and need only have no point in common; the sources' disjoint surfaces are two disjoint open parts of `U`. -/
def IsRibbonUnion (F : SurfaceDiagram U A B) (G : SurfaceDiagram U A' B')
    (H : SurfaceDiagram U X Y) : Prop :=
  Disjoint F.support G.support ∧ X.pts = A.pts ∪ A'.pts ∧ Y.pts = B.pts ∪ B'.pts ∧
    H.figure = F.figure ⊔ G.figure

end Published5

end
