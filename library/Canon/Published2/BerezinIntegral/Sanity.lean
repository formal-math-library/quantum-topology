/-
Tests for the Berezin integral.
-/
import Canon.Published2.BerezinIntegral
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-!
# Tests for `Published2.berezinIntegral`

* The product of all variables in their order has the integral `1`, products of fewer variables have
  the integral `0`, and this determines the integral.
* A linear change of variables multiplies the integral by a determinant, and exchanging two
  variables changes its sign.
* The integral over two variables reads off the coefficient of their product.
-/

namespace Published2.BerezinIntegralSanity

open ExteriorAlgebra Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} (b : Basis (Fin n) R M)

/-- The integral of a product of `n` vectors is their determinant. -/
theorem berezinIntegral_ιMulti (v : Fin n → M) : berezinIntegral b (ιMulti R n v) = b.det v := by
  rw [berezinIntegral, liftAlternating_apply_ιMulti, Pi.single_eq_same]

/-- The product of all variables has the integral `1`. -/
theorem berezinIntegral_ιMulti_self : berezinIntegral b (ιMulti R n b) = 1 := by
  rw [berezinIntegral_ιMulti, Basis.det_self]

/-- A product of more or fewer than `n` vectors has the integral `0`. -/
theorem berezinIntegral_ιMulti_of_ne {k : ℕ} (hk : k ≠ n) (v : Fin k → M) :
    berezinIntegral b (ιMulti R k v) = 0 := by
  rw [berezinIntegral, liftAlternating_apply_ιMulti, Pi.single_eq_of_ne hk]
  rfl

/-- **The two rules determine the integral.** -/
theorem eq_berezinIntegral (f : ExteriorAlgebra R M →ₗ[R] R) (h1 : f (ιMulti R n b) = 1)
    (h0 : ∀ k, k ≠ n → ∀ v : Fin k → M, f (ιMulti R k v) = 0) : f = berezinIntegral b := by
  refine lhom_ext fun k => ?_
  rcases eq_or_ne k n with rfl | hk
  · rw [(f.compAlternatingMap (ιMulti R k)).eq_smul_basis_det b, LinearMap.compAlternatingMap_apply, h1,
      one_smul]
    ext v
    exact (berezinIntegral_ιMulti b v).symm
  · ext v
    exact (h0 k hk v).trans (berezinIntegral_ιMulti_of_ne b hk v).symm

/-- **Change of variables.** -/
theorem berezinIntegral_basis (b' : Basis (Fin n) R M) :
    berezinIntegral b' = b'.det b • berezinIntegral b := by
  refine lhom_ext fun k => ?_
  rcases eq_or_ne k n with rfl | hk
  · rw [(LinearMap.compAlternatingMap _ (ιMulti R k)).eq_smul_basis_det b]
    ext v
    simp [berezinIntegral_ιMulti]
  · ext v
    simp [berezinIntegral_ιMulti_of_ne _ hk]

/-- The product of two variables in their order has the integral `1`. -/
theorem berezinIntegral_mul (b : Basis (Fin 2) R M) :
    berezinIntegral b (ι R (b 0) * ι R (b 1)) = 1 := by
  rw [← berezinIntegral_ιMulti_self b]
  simp [ιMulti_succ_apply, Matrix.vecTail]

/-- Over two variables the integral is the coefficient of their product. -/
theorem berezinIntegral_two (b : Basis (Fin 2) R M) (r x y c : R) :
    berezinIntegral b (algebraMap R _ r + x • ι R (b 0) + y • ι R (b 1) +
      c • (ι R (b 0) * ι R (b 1))) = c := by
  have h0 := berezinIntegral_ιMulti_of_ne b (k := 0) (by decide) ![]
  have h1 := fun v => berezinIntegral_ιMulti_of_ne b (k := 1) (by decide) ![v]
  simp only [ιMulti_succ_apply, ιMulti_zero_apply, Matrix.cons_val_zero, mul_one] at h0 h1
  simp only [map_add, map_smul, h1, Algebra.algebraMap_eq_smul_one, h0, berezinIntegral_mul b]
  simp

/-- In the other order the product of the two variables has the integral `-1`. -/
theorem berezinIntegral_two_swap (b : Basis (Fin 2) R M) :
    berezinIntegral b (ι R (b 1) * ι R (b 0)) = -1 := by
  rw [eq_neg_of_add_eq_zero_left (ι_add_mul_swap (b 1) (b 0)), map_neg, berezinIntegral_mul]

end Published2.BerezinIntegralSanity
