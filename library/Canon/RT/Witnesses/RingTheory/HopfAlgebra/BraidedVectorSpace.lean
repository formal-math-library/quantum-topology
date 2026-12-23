import Canon.RingTheory.HopfAlgebra.BraidedVectorSpace
import Canon.RingTheory.HopfAlgebra.BraidedVectorSpace.Sanity
import Mathlib.RingTheory.RootsOfUnity.Complex

open TensorProduct BraidedVectorSpace

namespace RT.Witnesses.RingTheory.HopfAlgebra.BraidedVectorSpace

/-- `ζ = exp(2πi/3)` is a primitive cube root of unity in `ℂ`. -/
theorem isPrimitiveRoot_zeta :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))) 3 :=
  Complex.isPrimitiveRoot_exp 3 (by norm_num)

/-- The primitive cube root of unity `ζ = exp(2πi/3)` as a unit of `ℂ`. -/
noncomputable def zeta : ℂˣ :=
  (isPrimitiveRoot_zeta.isUnit (by norm_num)).unit

theorem zeta_isPrimitiveRoot : IsPrimitiveRoot zeta 3 :=
  isPrimitiveRoot_zeta.isUnit_unit (by norm_num)

theorem zeta_pow_three : zeta ^ 3 = 1 :=
  zeta_isPrimitiveRoot.pow_eq_one

/-- The braiding scalars of type `A_2`: `q_ii = ζ`, `q_01 = ζ⁻¹`, `q_10 = 1`. -/
noncomputable def typeATwoScalar (i j : Fin 2) : ℂˣ :=
  if i = j then zeta else if i < j then zeta⁻¹ else 1

/-- The data of the braiding of type `A_2` over `ℂ` with `q = exp(2πi/3)` of order `N = 3`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §6.1, unnumbered (eq. 6.1). -/
noncomputable def typeATwoData : TypeAData ℂ 2 where
  order := 3
  two_lt_order := by norm_num
  q := zeta
  isPrimitiveRoot := zeta_isPrimitiveRoot
  scalar := typeATwoScalar
  exists_pow_eq_one i j := ⟨3, by norm_num, by
    fin_cases i <;> fin_cases j <;> simp [typeATwoScalar, zeta_pow_three, inv_pow]⟩
  scalar_self i := by simp [typeATwoScalar]
  scalar_mul_adjacent i j h := by
    fin_cases i <;> fin_cases j <;> simp_all [typeATwoScalar]
  scalar_mul_far i j h := by
    fin_cases i <;> fin_cases j <;> simp_all

/-- The braided vector space `V_2` of type `A_2` over `ℂ`: basis `x_0, x_1`, braiding
`c(x_i ⊗ x_j) = q_ij x_j ⊗ x_i` with `q = exp(2πi/3)`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §6.1, unnumbered (eq. 6.1). -/
noncomputable def typeATwoBraided : BraidedVectorSpace ℂ (Fin 2 →₀ ℂ) :=
  typeA typeATwoData

/-- In `V_2`, `c(x_0 ⊗ x_1) = ζ⁻¹ x_1 ⊗ x_0`. -/
theorem typeATwoBraided_braiding_zero_one :
    typeATwoBraided.braiding (Finsupp.single 0 1 ⊗ₜ Finsupp.single 1 1) =
      ((zeta⁻¹ : ℂˣ) : ℂ) • (Finsupp.single 1 1 ⊗ₜ Finsupp.single (0 : Fin 2) (1 : ℂ)) := by
  rw [typeATwoBraided, typeA_braiding_single]
  simp [typeATwoData, typeATwoScalar]

end RT.Witnesses.RingTheory.HopfAlgebra.BraidedVectorSpace

