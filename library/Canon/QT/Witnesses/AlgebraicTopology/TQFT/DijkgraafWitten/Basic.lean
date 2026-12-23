import Canon.AlgebraicTopology.TQFT.DijkgraafWitten.Basic
import Canon.AlgebraicTopology.TQFT.DijkgraafWitten.Basic.Sanity
import Mathlib.Analysis.Convex.PathConnected

open Set Topology
open scoped Manifold

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.DijkgraafWitten.Basic

/-- The plane `{y ∈ ℝ³ | y₀ = 0}`. -/
def plane : Set (EuclideanSpace ℝ (Fin 3)) := {y | y 0 = 0}

/-- The plane is convex. -/
theorem convex_plane : Convex ℝ plane := by
  intro x hx y hy a b _ _ _
  simp only [plane, mem_ofPred_eq] at hx hy ⊢
  simp [hx, hy]

/-- The plane is path-connected. -/
theorem isPathConnected_plane : IsPathConnected plane :=
  convex_plane.isPathConnected ⟨0, by simp [plane]⟩

/-- The plane lies in the closed half-space `{y₀ ≥ 0}`. -/
theorem plane_subset : plane ⊆ {y : EuclideanSpace ℝ (Fin 3) | 0 ≤ y 0} := fun y hy ↦ by
  simp only [plane, mem_ofPred_eq] at hy ⊢
  rw [hy]

/-- The boundary plane `{x ∈ ℝ³₊ | x₀ = 0}` of the half-space `ℝ³₊`. -/
def boundaryPlane : Set (EuclideanHalfSpace 3) := {x | x.1 0 = 0}

/-- The boundary plane is path-connected: it is the preimage of the plane of `ℝ³` under the
inclusion of the half-space. -/
theorem isPathConnected_boundaryPlane : IsPathConnected boundaryPlane :=
  isPathConnected_plane.preimage_coe plane_subset

/-- The boundary of the half-space `ℝ³₊` under `𝓡∂ 3` is exactly the plane `x₀ = 0`. -/
theorem boundary_halfSpace : (𝓡∂ 3).boundary (EuclideanHalfSpace 3) = boundaryPlane := by
  ext x
  rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    extChartAt_self_apply, frontier_range_modelWithCornersEuclideanHalfSpace]
  show 0 = x.1 0 ↔ x.1 0 = 0
  exact eq_comm

/-- The origin, the basepoint `y` of the boundary plane. -/
def planeBase : boundaryPlane := ⟨0, show (0 : EuclideanSpace ℝ (Fin 3)) 0 = 0 by simp⟩

/-- The interior point `x₀ = (1, 0, 0)` of the half-space. -/
def interiorPoint : EuclideanHalfSpace 3 := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- `x₀` is not on the boundary: the tail of the model runs from the interior to `∂ℝ³₊`. -/
theorem interiorPoint_not_mem_boundaryPlane : interiorPoint ∉ boundaryPlane := by
  simp [interiorPoint, boundaryPlane]

/-- Model: the boundary plane `∂ℝ³₊` of the half-space `ℝ³₊`, based at the origin, with a tail
from the interior point `(1, 0, 0)`; its image is the whole (single) component of `∂ℝ³₊`. -/
def halfSpacePlane :
    _root_.DijkgraafWitten.BasedBoundaryComponent (EuclideanHalfSpace 3) interiorPoint where
  carrier := boundaryPlane
  pathConnectedSpace := isPathConnected_iff_pathConnectedSpace.1 isPathConnected_boundaryPlane
  base := planeBase
  incl := ⟨Subtype.val, continuous_subtype_val⟩
  isEmbedding_incl := IsEmbedding.subtypeVal
  range_incl_subset := by
    rw [boundary_halfSpace]
    rintro _ ⟨y, rfl⟩
    exact y.2
  range_incl_eq := by
    rw [boundary_halfSpace]
    change range (Subtype.val : boundaryPlane → EuclideanHalfSpace 3) =
      connectedComponentIn boundaryPlane (planeBase : EuclideanHalfSpace 3)
    rw [Subtype.range_val,
      isPathConnected_boundaryPlane.isConnected.isPreconnected.connectedComponentIn planeBase.2]
  tail := PathConnectedSpace.somePath interiorPoint _

/-- The image of the model's surface is the boundary plane. -/
theorem range_halfSpacePlane_incl : range halfSpacePlane.incl = boundaryPlane := by
  change range (Subtype.val : boundaryPlane → EuclideanHalfSpace 3) = boundaryPlane
  exact Subtype.range_val

/-- The image of the model's surface is all of `∂ℝ³₊`. -/
theorem range_halfSpacePlane_incl_eq_boundary :
    range halfSpacePlane.incl = (𝓡∂ 3).boundary (EuclideanHalfSpace 3) := by
  rw [range_halfSpacePlane_incl, boundary_halfSpace]

end QT.Witnesses.AlgebraicTopology.TQFT.DijkgraafWitten.Basic
