import Canon.Other.Proofs.Knot.Tangle.SlicedRealisation
import Canon.Other.Proofs.Manifold.RibbonGraphCover

/-!
# A drawn point of a strand carried into a manifold

The strands of a diagram are read in space as points with colours and directions, framed by the
plane. Carried by a map of space they are compared with the strands of a graph in a manifold.

## Main definitions

* `Canon.placeStrand`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

/-- A drawn point of a strand carried into a manifold by a map `φ` of space: its colour, the
image of the point with the image of the plane framing, and the ray of the image of the
direction. -/
def placeStrand {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {κ : Type*} (φ : EuclideanSpace ℝ (Fin 3) → N)
    (q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    κ × TangentBundle (𝓡 3) N × Set (EuclideanSpace ℝ (Fin 3)) :=
  (q.1, ⟨φ q.2.1, differential (𝓡 3) (𝓡 3) φ q.2.1 (planeFraming q.2.2)⟩,
    (fun a : ℝ ↦ a • differential (𝓡 3) (𝓡 3) φ q.2.1 q.2.2) '' Ioi 0)

end Canon

end
