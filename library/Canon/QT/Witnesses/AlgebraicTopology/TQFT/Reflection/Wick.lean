import Canon.AlgebraicTopology.TQFT.Reflection.Wick
import Canon.AlgebraicTopology.TQFT.Reflection.Wick.Sanity

open Complex
open scoped ComplexConjugate

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.Reflection.Wick

/-- The Wick rotation `z ↦ e^{-izE}` (`Im z ≤ 0`) of the one-dimensional system with Hamiltonian
`E ≥ 0` and `ℏ = 1`: contractive on the closed lower half-plane since `Re(-izE) = E · Im z ≤ 0`,
entire, with boundary value `U_t = e^{-itE}` on the real axis. -/
def scalarWickRotation (E : ℝ) (hE : 0 ≤ E) : (WickSanity.scalarSystem E).WickRotation where
  toFun z := exp (-(I * (z * E))) • ContinuousLinearMap.id ℂ ℂ
  toFun_ofReal _ := rfl
  toFun_add z w _ _ := ContinuousLinearMap.ext_ring (by
    show exp (-(I * ((z + w) * E))) * 1 = exp (-(I * (z * E))) * (exp (-(I * (w * E))) * 1)
    rw [mul_one, mul_one, ← Complex.exp_add]
    congr 1
    ring)
  norm_toFun_le z hz := by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Complex.norm_exp, Real.exp_le_one_iff]
    simpa using mul_nonpos_of_nonpos_of_nonneg hz hE
  differentiableOn := ((((differentiable_id.mul_const (E : ℂ)).const_mul I).neg.cexp
    ).smul_const (ContinuousLinearMap.id ℂ ℂ)).differentiableOn
  continuousOn x := Continuous.continuousOn (by
    show Continuous fun z : ℂ => exp (-(I * (z * E))) * x
    fun_prop)

/-- The Wick rotation of the one-dimensional system with energy `E = 1` (`ℋ = ℂ`, `ℏ = 1`,
`U_t = e^{-it}`): `z ↦ e^{-iz}` on `Im z ≤ 0`, imaginary-time evolution `τ ↦ e^{-τ}`. -/
def wickE1 : (WickSanity.scalarSystem 1).WickRotation :=
  scalarWickRotation 1 zero_le_one

/-- The imaginary-time evolution of `scalarWickRotation E hE` is the decaying `τ ↦ e^{-τE}`. -/
theorem imaginaryTimeEvolution_scalarWickRotation (E : ℝ) (hE : 0 ≤ E) (τ : ℝ) :
    (scalarWickRotation E hE).imaginaryTimeEvolution τ =
      exp (-((τ : ℂ) * E)) • ContinuousLinearMap.id ℂ ℂ := by
  show exp (-(I * (-((τ : ℂ) * I) * E))) • _ = _
  rw [show -(I * (-((τ : ℂ) * I) * E)) = -((τ : ℂ) * E) by linear_combination (τ * E : ℂ) * I_sq]

end QT.Witnesses.AlgebraicTopology.TQFT.Reflection.Wick

