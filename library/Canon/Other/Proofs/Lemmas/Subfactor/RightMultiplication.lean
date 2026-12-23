import Canon.Other.Proofs.Lemmas.Subfactor.Averaging

/-!
# The right multiplications on `L²(M)`

Right multiplication is linear and carries the adjoint to the adjoint.

## Main results

* `Canon.FiniteVonNeumannAlgebra.rightMul_sum`
* `Canon.FiniteVonNeumannAlgebra.star_rightMul`
-/

universe u

namespace Canon.FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

theorem rightMul_add (a b : M) : rightMul (a + b) = rightMul a + rightMul b := by
  refine ContinuousLinearMap.ext fun ζ => ?_
  refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (funext fun x => ?_)) ζ
  simp [mul_add]

theorem rightMul_smul (c : ℂ) (a : M) : rightMul (c • a) = c • rightMul a := by
  refine ContinuousLinearMap.ext fun ζ => ?_
  refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (funext fun x => ?_)) ζ
  simp

theorem rightMul_sum {κ : Type*} (s : Finset κ) (a : κ → M) :
    rightMul (∑ i ∈ s, a i) = ∑ i ∈ s, rightMul (a i) :=
  map_sum (AddMonoidHom.mk' (rightMul (M := M)) rightMul_add) a s

theorem star_rightMul (a : M) : star (rightMul a) = rightMul (star a) := by
  rw [ContinuousLinearMap.star_eq_adjoint, adjoint_rightMul]

end Canon.FiniteVonNeumannAlgebra
