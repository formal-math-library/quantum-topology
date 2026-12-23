import Canon.Skein.Module.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open scoped Manifold

namespace EuclideanOrientation

/-- The basis `e₁, e₂, e₃` of coordinate vectors in `ℝ³ = EuclideanSpace ℝ (Fin 3)`, with its
index type changed from `Fin 3` to `Fin (finrank ℝ ℝ³)`. -/
def stdBasis :
    Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr finrank_euclideanSpace_fin.symm)

/-- `ℝ³` with its usual orientation: each tangent space is oriented by `e₁, e₂, e₃`, where
`EuclideanSpace ℝ (Fin 3)` carries its charts as a model space. For `eventually_det_pos` no
shrinking to a neighbourhood is needed. Every extended chart is the identity map, and so is its
derivative, which leaves the determinant between two bases of equal orientation, a positive
number.
Catalogue: qt-def-kauffman-bracket-skein-module. -/
def euclideanThreeOrientation : ManifoldOrientation
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) where
  toFun _ := stdBasis.orientation
  eventually_det_pos _ := by
    refine Filter.Eventually.of_forall fun _ u v hu hv ↦ ?_
    -- the chart is the identity
    rw [extChartAt_model_space_eq_id]
    -- and so is its derivative
    rw [PartialEquiv.refl_coe, mfderiv_id]
    refine (u.orientation_eq_iff_det_pos v).mp ?_
    exact hu.trans hv.symm

/-- A description of `euclideanThreeOrientation` in explicit terms. Its value at any point of `ℝ³`
is the orientation of `e₁, e₂, e₃` (spelled out here, with indices in `Fin (finrank ℝ ℝ³)`), and
the positively oriented bases are precisely those with positive determinant relative to
`e₁, e₂, e₃`.
Catalogue: qt-def-kauffman-bracket-skein-module. -/
theorem euclideanThreeOrientation_toFun
    (p : EuclideanSpace ℝ (Fin 3)) (c : Module.Basis
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
      ℝ (EuclideanSpace ℝ (Fin 3))) :
    euclideanThreeOrientation.toFun p =
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr
          finrank_euclideanSpace_fin.symm)).orientation
      ∧ (c.orientation = euclideanThreeOrientation.toFun p
        ↔ 0 < ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr
          finrank_euclideanSpace_fin.symm)).det c) := by
  refine ⟨rfl, fun same ↦ ?_, fun pos ↦ ?_⟩
  · exact (stdBasis.orientation_eq_iff_det_pos c).mp same.symm
  · exact ((stdBasis.orientation_eq_iff_det_pos c).mpr pos).symm

end EuclideanOrientation
