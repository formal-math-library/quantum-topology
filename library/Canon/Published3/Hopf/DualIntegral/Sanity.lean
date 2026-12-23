/-
Tests for the isomorphism with the dual space that a left integral gives, and for the dual integral.
-/
import Canon.Published3.Hopf.DualIntegral
import Canon.Lemmas.Hopf.Integral
import Canon.Lemmas.Hopf.IntegralField
import Canon.Lemmas.Hopf.SweedlerIntegral

/-!
# Tests for dual integrals

* The dual integral is the only left integral in the Hopf algebra on which the given one takes the
  value one.
* Group algebras: the coefficient of the neutral element is dual to the sum of the group elements.
* Sweedler's Hopf algebra, in which left and right integrals differ: the isomorphism at the
  group-like element, and the dual integral.
-/

namespace Published3

open Coalgebra HopfAlgebra Hopf

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]

/-- The isomorphism is linear over `H`, which acts on functionals by `(a • f) y = f (y * a)`. -/
theorem integralEquiv_mul (φ : H →ₗ[k] k) (hφ : IsLeftIntegralOn k φ) (h0 : φ ≠ 0) (a x y : H) :
    integralEquiv φ hφ h0 (a * x) y = integralEquiv φ hφ h0 x (y * a) :=
  congrArg φ (mul_assoc y a x).symm

/-- The isomorphism sends the unit to the given integral. -/
theorem integralEquiv_one (φ : H →ₗ[k] k) (hφ : IsLeftIntegralOn k φ) (h0 : φ ≠ 0) :
    integralEquiv φ hφ h0 1 = φ :=
  LinearMap.ext fun y => congrArg φ (mul_one y)

/-- The dual integral pairs with `H` as the counit does. -/
theorem apply_mul_dualIntegral (φ : H →ₗ[k] k) (hφ : IsLeftIntegralOn k φ) (h0 : φ ≠ 0) (y : H) :
    φ (y * dualIntegral φ hφ h0) = counit (R := k) y :=
  LinearMap.congr_fun ((integralEquiv φ hφ h0).apply_symm_apply counit) y

/-- The dual integral is a left integral in `H`. -/
theorem isLeftIntegral_dualIntegral (φ : H →ₗ[k] k) (hφ : IsLeftIntegralOn k φ) (h0 : φ ≠ 0) :
    IsLeftIntegral k (dualIntegral φ hφ h0) := by
  intro x
  apply (integralEquiv φ hφ h0).injective
  refine LinearMap.ext fun y => ?_
  rw [integralEquiv_mul, map_smul]
  have h : ∀ z, integralEquiv φ hφ h0 (dualIntegral φ hφ h0) z = counit (R := k) z :=
    apply_mul_dualIntegral φ hφ h0
  rw [h, LinearMap.smul_apply, h, Bialgebra.counit_mul, smul_eq_mul, mul_comm]

/-- The given integral takes the value one on the dual integral. -/
theorem apply_dualIntegral (φ : H →ₗ[k] k) (hφ : IsLeftIntegralOn k φ) (h0 : φ ≠ 0) :
    φ (dualIntegral φ hφ h0) = 1 := by
  have h := apply_mul_dualIntegral φ hφ h0 1
  rwa [one_mul, Bialgebra.counit_one] at h

/-- A left integral in `H` on which the given integral takes the value one is the dual integral. -/
theorem eq_dualIntegral (φ : H →ₗ[k] k) (hφ : IsLeftIntegralOn k φ) (h0 : φ ≠ 0) {Λ : H}
    (hΛ : IsLeftIntegral k Λ) (h1 : φ Λ = 1) : Λ = dualIntegral φ hφ h0 := by
  rw [dualIntegral, LinearEquiv.eq_symm_apply]
  refine LinearMap.ext fun y => ?_
  change φ (y * Λ) = _
  rw [hΛ y, map_smul, h1, smul_eq_mul, mul_one]

/-- The coefficient of the neutral element in the algebra of a finite group is dual to the sum of
the group elements. -/
theorem dualIntegral_groupAlgebra {G : Type*} [Group G] [Fintype G] (h0 : coeffOne k G ≠ 0) :
    dualIntegral (coeffOne k G) isLeftIntegralOn_coeffOne h0 = groupSum k G :=
  (eq_dualIntegral _ _ h0 isLeftIntegral_groupSum (groupSum_coeff 1)).symm

/-- In Sweedler's Hopf algebra the isomorphism of the integral `x ↦ 1` sends the group-like element
`g` to minus the coefficient of `g * x`: the functional is multiplied from the right, and `g * x * g
= -x`. -/
theorem integralEquiv_sweedler (h0 : Sweedler.coeffXLin (R := k) ≠ 0) (y : Sweedler k) :
    integralEquiv (Sweedler.coeffXLin (R := k)) Sweedler.rid_lTensor_coeffXLin_comul h0
      Sweedler.g y = -y.coeffGX := by
  change (y * Sweedler.g).coeffX = _
  simp

/-- The dual integral in Sweedler's Hopf algebra is `x + g * x`. -/
theorem dualIntegral_sweedler (h0 : Sweedler.coeffXLin (R := k) ≠ 0) :
    dualIntegral (Sweedler.coeffXLin (R := k)) Sweedler.rid_lTensor_coeffXLin_comul h0 =
      Sweedler.x + Sweedler.gx := by
  symm
  refine eq_dualIntegral _ _ h0 (fun y => ?_) ?_
  · ext <;> simp
  · simp

end Published3
