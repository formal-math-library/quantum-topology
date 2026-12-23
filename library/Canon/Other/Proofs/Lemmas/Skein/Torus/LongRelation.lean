import Canon.Other.Proofs.Lemmas.Skein.Torus.Capping
import Canon.Other.Proofs.Lemmas.Skein.Torus.ProductFormula
import Canon.Other.Proofs.Lemmas.Skein.Torus.ThreeGenerator.Spanning

/-!
# The long relation on the torus

The product-to-sum formula makes the threaded curves of slopes `(1, 0)`, `(0, 1)` and `(1, 1)`
satisfy the long relation, so filling the puncture kills the long element of the three standard
curves.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Skein.Torus

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The long element of the three standard curves of the punctured torus. -/
def longElement : SkeinAlgebra puncturedOrientation R A :=
  ThreeGenerator.longElement A ![puncturedClass A x₁, puncturedClass A x₂, puncturedClass A x₃]

/-- The square of a threaded element is the threaded double plus two. -/
lemma threaded_sq (p q : ℤ) : threaded A p q ^ 2 = threaded A (2 * p) (2 * q) + (2 : R) • 1 := by
  rw [pow_two, threaded_mul_threaded, mul_comm q p, sub_self, neg_zero, zpow_zero, Units.val_one,
    one_smul, one_smul, sub_self, sub_self, threaded_zero_zero, two_mul, two_mul,
    ← Algebra.algebraMap_eq_smul_one, map_ofNat]

/-- Filling the puncture kills the long element. -/
theorem capping_longElement : capping A (longElement A) = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := capping_standardCurves A
  have h123 : threaded A 1 0 * threaded A 0 1 * threaded A 1 1 =
      (A : R) • threaded A 1 1 ^ 2 + (A : R) • threaded A 2 0 +
        ((A ^ (-3 : ℤ) : Rˣ) : R) • threaded A 0 2 := by
    rw [threaded_mul_threaded A 1 0 0 1, add_mul, smul_mul_assoc, smul_mul_assoc, ← pow_two,
      show threaded A (1 - 0) (0 - 1) * threaded A 1 1 = _ from threaded_mul_threaded A _ _ _ _,
      smul_add, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    norm_num [add_assoc]
    rw [← threaded_neg A 0 (-2), neg_zero, neg_neg, pow_two]
  simp only [longElement, ThreeGenerator.longElement, Matrix.cons_val, map_sub, map_add, map_smul,
    map_mul, map_pow, map_one, h₁, h₂, h₃, h123]
  rw [smul_add, smul_add, threaded_sq, threaded_sq]
  have h3 : (A : R) * ((A ^ (-3 : ℤ) : Rˣ) : R) = ((A ^ (-2 : ℤ) : Rˣ) : R) := by
    rw [← Units.val_mul, ← zpow_one_add]
    norm_num
  rw [smul_smul, smul_smul, smul_smul, h3, ← pow_two, ← Units.val_pow_eq_pow_val]
  norm_num only [smul_add]
  module

end Canon.Skein.Torus
