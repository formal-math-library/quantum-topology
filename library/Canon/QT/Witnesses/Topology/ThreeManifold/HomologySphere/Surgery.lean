import Canon.Topology.ThreeManifold.HomologySphere.Surgery
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section

namespace QT.Witnesses.Topology.ThreeManifold.HomologySphere.Surgery

open Metric

/-- The 3-sphere `S³ ⊂ ℝ⁴`, the intended carrier of the first `IntegralHomologySphere`. -/
abbrev threeSphere : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- `ℝ⁴` has dimension `3 + 1`, so `S³` is charted on `E³`. -/
instance threeSphere.fact_finrank : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨by simp⟩

/-- `S³` is connected. -/
instance threeSphere.connectedSpace : ConnectedSpace threeSphere :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace]; norm_num) 0 zero_le_one)

/-- `S³` carries every instance field of `IntegralHomologySphere` (charts on `E³`, compact,
Hausdorff, connected); only `orientation` and `h₁` are missing. -/
theorem threeSphere_instances :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) threeSphere) ∧ CompactSpace threeSphere ∧
      T2Space threeSphere ∧ ConnectedSpace threeSphere :=
  ⟨⟨inferInstance⟩, inferInstance, inferInstance, inferInstance⟩

end QT.Witnesses.Topology.ThreeManifold.HomologySphere.Surgery
