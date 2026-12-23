/-
Ideal triangulations without loop edges of marked surfaces.
-/
import Canon.Manifold.Orientation
import Canon.Surface.IdealTriangulation
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Existence of ideal triangulations

A marked surface is a compact oriented smooth surface, possibly with boundary and possibly
disconnected, with a finite set `M` of marked points.  Its ideal triangulations are those of the
surface with the marked points removed.
-/

open scoped Manifold ContDiff

namespace Surface

/-- After finitely many marked points are added, a marked surface has an ideal triangulation in
which every edge has two different endpoints: exactly two of the marked points lie in the closure
of the edge.

Catalogue: qt-thm-w-port-exists-idealtriangulation -/
theorem exists_idealTriangulation_without_loops {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) :
    ∃ V : Finset S, M ⊆ V ∧
      ∃ (F E : Type) (T : IdealTriangulation ↥(↑V : Set S)ᶜ F E),
        ∀ e : E, ∃ a b : S, a ≠ b ∧ closure (Subtype.val '' T.edgeSet e) ∩ ↑V = {a, b} := sorry

end Surface
