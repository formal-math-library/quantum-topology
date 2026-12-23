import Canon.Skein.Surface.Triangulation.Ideal
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Sqrt


noncomputable section

open Matrix
open scoped MatrixGroups

abbrev CombinatorialTriangulation.ShearParameters (Δ : CombinatorialTriangulation) : Type :=
  {e : Δ.Edge // Δ.IsInteriorEdge e} → {x : ℝ // 0 < x}

/-- The parameters of a system of shear parameters, read on all the edges: the parameter of an
interior edge, and the value `1` on an edge of the boundary, which carries no parameter. -/
def CombinatorialTriangulation.ShearParameters.weight {Δ : CombinatorialTriangulation}
    (X : Δ.ShearParameters) : Δ.Edge → ℝ :=
  Function.extend (Subtype.val : {e : Δ.Edge // Δ.IsInteriorEdge e} → Δ.Edge)
    (fun e => (X e : ℝ)) 1

namespace UpperHalfPlane

def shearMatrix (X : {x : ℝ // 0 < x}) : SL(2, ℝ) :=
  ⟨!![0, -√X; (√(X : ℝ))⁻¹, 0], by
    rw [det_fin_two_of]
    simp only [mul_zero, neg_mul, zero_sub, neg_neg, mul_inv_cancel₀ (Real.sqrt_pos.2 X.2).ne']⟩

end UpperHalfPlane
