/-
Statement: invariance of the 3-cocycle state sum of surface-knots.
-/
import Canon.SurfaceKnot.StateSum
import Canon.SurfaceKnot.RosemanMove

/-!
# The quandle 3-cocycle invariant of surface-knots: statement
-/

open scoped Manifold ContDiff

namespace SurfaceKnot

universe u v w

/-- **Roseman-move invariance of the quandle `3`-cocycle state sum.**  Let `θ` be a `3`-cocycle of
a finite quandle.  A generic diagram of a surface-knot has finitely many colourings and finitely
many triple points; a Roseman move leads from one generic diagram to another and leaves the state sum
unchanged; hence ambient isotopic surface-knots with generic projections have equal state sums.

Catalogue: qt-thm-w-roseman-move-invariance-of-the-quandle-3-cocycle
First proved or stated (we believe): Carter, Jelsovsky, Kamada, Langford, Saito (1999), Quandle Cohomology and State-sum Invariants of Knotted Curves and Surfaces. -/
theorem stateSum_invariant {X : Type u} [Quandle X] [Finite X] {G : Type v} [CommGroup G]
    (θ : X → X → X → G) (hθ : Quandle.IsThreeCocycle θ)
    {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]
    {N : Type w} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
    [IsManifold (𝓡 2) ∞ N] [CompactSpace N] [T2Space N]
    (K : SurfaceKnot M) (K' : SurfaceKnot N) :
    (K.HasGenericProjection → Finite (K.Colouring X) ∧ Finite K.TriplePoint) ∧
      (∀ T : RosemanMoveType, IsRosemanMove T K K' →
        K.HasGenericProjection ∧ K'.HasGenericProjection ∧ K.stateSum θ = K'.stateSum θ) ∧
      (K.AmbientIsotopic K' → K.HasGenericProjection → K'.HasGenericProjection →
        K.stateSum θ = K'.stateSum θ) :=
  sorry

end SurfaceKnot
