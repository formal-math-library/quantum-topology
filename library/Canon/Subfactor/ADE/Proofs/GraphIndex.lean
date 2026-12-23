import Canon.Lemmas.Subfactor.ADE.ArmCount
import Canon.Subfactor.ADE.Proofs.Shapes

/-!
# The index of a subfactor with a Dynkin principal graph

A subfactor whose principal graph is a tree with three arms and fitting angle `x` has index
`4 cos² x`, which is less than `4`: at finite depth the index is the squared norm of the graph.

## Main results

* `Subfactor.ArmAngle.jonesIndex_eq`, `Subfactor.ArmAngle.jonesIndex_lt_four`.
-/

open scoped ENNReal
open Real

namespace Subfactor.ArmAngle

open VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {V : Type*} {Γ : PointedGraph V} {p q r : ℕ}

/-- The index of a subfactor whose principal graph is a tree with three arms. -/
theorem jonesIndex_eq (A : ArmAngle p q r) (hΓ : VonNeumannAlgebra.IsPrincipalGraph N M Γ)
    (h : Γ.UnderlyingIsomorphic (PointedGraph.threeArmTree p q r)) :
    jonesIndex N M = ENNReal.ofReal ((2 * cos A.x) ^ 2) := by
  have hfin : Finite V := by
    obtain ⟨e, -⟩ := h
    exact Finite.of_equiv _ e.symm
  have hdepth := Subfactor.isFiniteDepth_of_finite hΓ.2.2.2.2
  rw [← ((sq_graphNorm_le_jonesIndex_of_isPrincipalGraph hΓ.1 hΓ.2.1 hΓ.2.2.1 hΓ.2.2.2.1
      hΓ.2.2.2.2).2 hdepth).1,
    Subfactor.graphNorm_eq_of_underlyingIsomorphic h, A.graphNorm_threeArmTree,
    ENNReal.ofReal_pow A.two_cos_pos.le]

/-- A subfactor whose principal graph is a tree with three arms and a fitting angle has index less
than `4`. -/
theorem jonesIndex_lt_four (A : ArmAngle p q r) (hΓ : VonNeumannAlgebra.IsPrincipalGraph N M Γ)
    (h : Γ.UnderlyingIsomorphic (PointedGraph.threeArmTree p q r)) :
    jonesIndex N M < 4 := by
  rw [A.jonesIndex_eq hΓ h, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  have h0 := A.two_cos_pos
  have h1 : cos A.x < cos 0 := cos_lt_cos_of_nonneg_of_le_pi le_rfl
    (by linarith [A.lt_pi_div_two, pi_pos]) A.pos
  rw [cos_zero] at h1
  nlinarith

end Subfactor.ArmAngle
