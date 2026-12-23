/-
Tests for Eichler transformations.
-/
import Canon.Lemmas.Links3.LinearAlgebra.EichlerTransformation
import Canon.Published3.LinearAlgebra.EichlerTransformation
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Tests for Eichler transformations

* An Eichler transformation preserves the alternating form and fixes the vector.
* For `r = 0` it is a transvection.
* The product of two of them is one of them, and they do not commute in general.
* Values in the standard symplectic module of rank four; when `r` is not orthogonal to `a` the
  formula can give a map that is not injective.
-/

namespace Published3.EichlerTransformationSanity

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {ω : LinearMap.BilinForm R M}
  {a r r' : M}

/-- An Eichler transformation preserves the form. -/
theorem isometry (hω : ω.IsAlt) (h : ω a r = 0) (k : R) (v w : M) :
    ω (eichlerTransformation ω a r k v) (eichlerTransformation ω a r k w) = ω v w :=
  apply_eichlerTransformation hω h k v w

/-- It fixes the vector `a`. -/
theorem fixes (hω : ω.IsAlt) (h : ω a r = 0) (k : R) : eichlerTransformation ω a r k a = a := by
  have hr : ω r a = 0 := by rw [← hω.neg_eq, h, neg_zero]
  simp [eichlerTransformation_apply, hω a, hr]

/-- For `r = 0` it is the transvection along `a`. -/
theorem transvection (k : R) (v : M) :
    eichlerTransformation ω a 0 k v = v + (k * ω a v) • a := by
  simp [eichlerTransformation_apply, smul_smul, mul_comm]

/-- The product of two Eichler transformations. -/
theorem comp (hω : ω.IsAlt) (h : ω a r = 0) (h' : ω a r' = 0) (k k' : R) :
    eichlerTransformation ω a r k ∘ₗ eichlerTransformation ω a r' k' =
      eichlerTransformation ω a (r + r') (k + k' + ω r r') :=
  eichlerTransformation_comp hω h h' k k'

/-- The standard symplectic form of the module `ℤ⁴`, with the symplectic pairs of basis vectors
`e₀, e₁` and `e₂, e₃`. -/
def form : LinearMap.BilinForm ℤ (Fin 4 → ℤ) :=
  Matrix.toBilin' !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

/-- The values of an Eichler transformation of `ℤ⁴` at `a = e₀`, with `r = e₂` and `k = 5`. -/
theorem values : ∀ i : Fin 4,
    eichlerTransformation form ![1, 0, 0, 0] ![0, 0, 1, 0] 5 (Pi.single i 1) =
      ![![1, 0, 0, 0], ![5, 1, 1, 0], ![0, 0, 1, 0], ![1, 0, 0, 1]] i := by
  decide +kernel

/-- When `r` is not orthogonal to `a` the formula does not give an isometry: here `a` goes to zero.
-/
theorem not_orthogonal :
    eichlerTransformation form ![1, 0, 0, 0] ![0, 1, 0, 0] 0 ![1, 0, 0, 0] = 0 := by
  decide +kernel

end Published3.EichlerTransformationSanity
