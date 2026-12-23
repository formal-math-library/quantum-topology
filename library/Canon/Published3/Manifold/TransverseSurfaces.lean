/-
Compact submanifolds of a manifold in transverse position.
-/
import Canon.Geometry.Manifold.EmbeddedSubmanifoldWithCorners
import Canon.Manifold.Intersection
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Transverse surfaces

Two submanifolds of a manifold are transverse when at every common point their tangent spaces span
the tangent space of the manifold.  Two surfaces in a 3-manifold then meet in curves, and a surface
and a curve in points.  A submanifold is given here as a subset of the manifold.

## Main definitions

* `Published3.AreTransverseSurfaces IS IT I S T`: the subsets `S` and `T` are compact submanifolds
  and meet transversally.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E ES ET H HS HT : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [NormedAddCommGroup ET] [NormedSpace ℝ ET]
  [TopologicalSpace H] [TopologicalSpace HS] [TopologicalSpace HT] (IS : ModelWithCorners ℝ ES HS)
  (IT : ModelWithCorners ℝ ET HT) (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The subsets `S` and `T` of the manifold `M` are **transverse compact submanifolds**, surfaces if
the models `IS` and `IT` have dimension two: at each common point the tangent spaces of `S` and `T`
together span the tangent space of `M`. The first submanifold is properly embedded: it may have a
boundary, which is the part of it that lies on the boundary of `M`. The second one has no boundary
and lies in the interior of `M`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.315; Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.314.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §6.12, Definition; Friedl, Nagel, Orson and
Powell, A survey of the foundations of four-manifold theory, arXiv:1910.07372, Definition 10.1
Convention: submanifolds are subsets that have a smooth structure for which the inclusion is an embedding; they need not be connected or oriented, and `M` need not be compact or oriented. -/
structure AreTransverseSurfaces (S T : Set M) : Prop where
  /-- The first submanifold is compact. -/
  isCompact_left : IsCompact S
  /-- The second submanifold is compact. -/
  isCompact_right : IsCompact T
  /-- The second submanifold lies in the interior of the manifold. -/
  subset_interior : T ⊆ I.interior M
  /-- The two subsets are submanifolds with the right boundaries, and their inclusions are
  transverse. -/
  exists_structures : ∃ (_ : ChartedSpace HS S) (_ : IsManifold IS ∞ S) (_ : ChartedSpace HT T)
    (_ : IsManifold IT ∞ T), Manifold.IsEmbeddedSubmanifold IS I (Subtype.val : S → M) ∧
      Manifold.IsEmbeddedSubmanifold IT I (Subtype.val : T → M) ∧
        Subtype.val ⁻¹' I.boundary M = IS.boundary S ∧ IT.boundary T = ∅ ∧
          Manifold.Transverse IS IT I (Subtype.val : S → M) (Subtype.val : T → M)

end Published3
