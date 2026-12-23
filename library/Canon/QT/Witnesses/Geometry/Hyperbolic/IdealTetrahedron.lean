import Canon.Geometry.Hyperbolic.IdealTetrahedron
import Canon.Geometry.Hyperbolic.IdealTetrahedron.Sanity

noncomputable section

open scoped OnePoint
open Complex UpperHalfSpace

namespace QT.Witnesses.Geometry.Hyperbolic.IdealTetrahedron

/-- The base point `j = (0, 0, 1)` of hyperbolic 3-space in the upper half-space model. -/
def basePoint : UpperHalfSpace := ⟨!₂[0, 0, 1], by simp⟩

/-- The base point has height `1`. -/
theorem basePoint_height : (basePoint : EuclideanSpace ℝ (Fin 3)) 2 = 1 := rfl

/-- The regular ideal tetrahedron `Δ(π/3, π/3, π/3)`: vertices `∞, 0, 1, 1/2 + (√3/2) i`, seen
from `∞` as the equilateral triangle `0, 1, e^{iπ/3}`; its four null Hermitian matrices are
linearly independent. -/
def regular : IdealTetrahedron where
  vertex := ![∞, (0 : ℂ), (1 : ℂ), (⟨1 / 2, √3 / 2⟩ : ℂ)]
  linearIndependent := by
    have h3 : (0 : ℝ) < √3 := by positivity
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h00 := congrArg Complex.re (congrFun (congrFun hc 0) 0)
    have h11 := congrArg Complex.re (congrFun (congrFun hc 1) 1)
    have h01 := congrArg Complex.re (congrFun (congrFun hc 0) 1)
    have h01' := congrArg Complex.im (congrFun (congrFun hc 0) 1)
    simp [idealPointMatrix, Fin.sum_univ_four] at h00 h11 h01 h01'
    rw [h01'] at h00 h11 h01
    intro i
    fin_cases i <;> simp <;> linarith

/-- `regular` is the tetrahedron `Δ(π/3, π/3, π/3)` of the module. -/
theorem regular_toSet :
    regular.toSet = idealTetrahedronOfAngles (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) := by
  rw [idealTetrahedronOfAngles, UpperHalfSpace.Sanity.angleVertex_regular]
  rfl

end QT.Witnesses.Geometry.Hyperbolic.IdealTetrahedron

