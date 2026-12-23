import Canon.Hecke.JonesWenzl
import Canon.Lemmas.Hecke.LevelRoots
import Canon.Lemmas.Hecke.PermSum
import Canon.Lemmas.Hecke.SkeinSymmetrizer
import Canon.Lemmas.Links2.HeckeA.WeightedSum
import Canon.Published2.HeckeSymmetrizer

/-!
# Tests of the symmetrizers of the Hecke algebra of type A

* The generators act by the scalar `b c` on both sides, the element is idempotent, and every product
  with it is a multiple of it.
* On two strands it is `(1 + c T) / (1 + b c ^ 2)`.
* For the parameters of the group algebra it is the average over the permutations.
* The normalising factor of the skein relation is a power of `s` times the quantum factorial.
* The Jones-Wenzl idempotent of the library at a root of unity is an image of it.
-/

namespace Published2.HeckeSymmetrizerSanity

open Garside.Perm HeckeA

variable {R : Type*} [CommRing R] {a b c : R}

/-- The generators act on the left by `b c`. -/
theorem T_mul_heckeSymmetrizer (h : b * c ^ 2 = a * c + 1) {m : ℕ} (i : Fin m) :
    (HeckeAlgebraB.T a b i : HeckeAlgebraB R a b (m + 1)) * heckeSymmetrizer a b c (m + 1) =
      (b * c) • heckeSymmetrizer a b c (m + 1) := by
  rw [heckeSymmetrizer, mul_smul_comm, T_mul_weightedSum h i, smul_comm]

/-- The generators act on the right by `b c`. -/
theorem heckeSymmetrizer_mul_T (h : b * c ^ 2 = a * c + 1) {m : ℕ} (i : Fin m) :
    heckeSymmetrizer a b c (m + 1) * (HeckeAlgebraB.T a b i : HeckeAlgebraB R a b (m + 1)) =
      (b * c) • heckeSymmetrizer a b c (m + 1) := by
  rw [heckeSymmetrizer, smul_mul_assoc, weightedSum_mul_T h i, smul_comm]

/-- The symmetrizer is idempotent. -/
theorem heckeSymmetrizer_mul_self (h : b * c ^ 2 = a * c + 1) (n : ℕ) :
    heckeSymmetrizer a b c n * heckeSymmetrizer a b c n = heckeSymmetrizer a b c n := by
  by_cases hu : IsUnit (∑ π : Equiv.Perm (Fin n), (b * c ^ 2) ^ invCount π)
  · rw [heckeSymmetrizer, smul_mul_smul_comm, weightedSum_mul_self h, smul_smul, mul_assoc,
      Ring.inverse_mul_cancel _ hu, mul_one]
  · rw [heckeSymmetrizer, Ring.inverse_non_unit _ hu, zero_smul, mul_zero]

/-- Every product with the symmetrizer is a multiple of it. -/
theorem exists_mul_heckeSymmetrizer (h : b * c ^ 2 = a * c + 1) (n : ℕ) (x : HeckeAlgebraB R a b n) :
    ∃ r : R, x * heckeSymmetrizer a b c n = r • heckeSymmetrizer a b c n := by
  refine ⟨∑ π, (standardBasis a b n).repr x π * (b * c) ^ invCount π, ?_⟩
  conv_lhs => rw [← (standardBasis a b n).sum_repr x]
  rw [Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [heckeSymmetrizer, smul_mul_smul_comm, standardBasis_mul_weightedSum h, smul_smul, smul_smul]
  congr 1
  ring

/-- On two strands the symmetrizer is `(1 + c T) / (1 + b c ^ 2)`. -/
theorem heckeSymmetrizer_two (a b c : R) :
    heckeSymmetrizer a b c 2 =
      Ring.inverse (1 + b * c ^ 2) • (1 + c • (HeckeAlgebraB.T a b (0 : Fin 1) : HeckeAlgebraB R a b 2)) := by
  have h1 : (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) = adjSwap (0 : Fin 1) := rfl
  rw [heckeSymmetrizer, sum_perm_fin_two, sum_perm_fin_two, h1, invCount_adjSwap, invCount_one, pow_zero, pow_one,
    pow_zero, pow_one, one_smul, standardBasis_one, standardBasis_adjSwap]

/-- For the parameters of the group algebra the symmetrizer is the average over the permutations. -/
theorem heckeSymmetrizer_zero_one (n : ℕ) :
    heckeSymmetrizer (0 : ℚ) 1 1 n = (n.factorial : ℚ)⁻¹ • ∑ π, standardBasis 0 1 n π := by
  simp [heckeSymmetrizer, Fintype.card_perm]

/-- The normalising sum of the row idempotent for the skein relation `x⁻¹ σ - x σ⁻¹ = s - s⁻¹`. -/
theorem sum_pow_eq_qFactorial (x s : Rˣ) (n : ℕ) :
    ∑ π : Equiv.Perm (Fin n), ((x : R) ^ 2 * (↑x⁻¹ * s) ^ 2) ^ invCount π =
      (s : R) ^ n.choose 2 * QuantumGroup.qFactorial s n := by
  rw [← mul_pow, Units.mul_inv_cancel_left, sum_pow_invCount, QuantumGroup.prod_sum_sq_pow]

/-- The Jones-Wenzl idempotent `f_n` of the library is the image of the symmetrizer in the quotient
of the algebra of braids. -/
theorem map_heckeSymmetrizer (N K : ℕ) (hN : N ≠ 0) {m : ℕ} {a b : ℂ} (hb : b * Hecke.levelRoot N K ^ 2 = 1)
    (φ : HeckeAlgebraB ℂ a b (m + 1) →ₐ[ℂ] Hecke.LevelBraidQuotient N K (m + 1))
    (hφ : ∀ i : Fin m, φ (HeckeAlgebraB.T a b i) =
      Hecke.LevelBraidQuotient.ofBraid N K (Braid.BraidGroup.σ (n := m + 1) i)) :
    φ (heckeSymmetrizer a b (Hecke.levelRoot N K ^ (1 + N)) (m + 1)) =
      (Hecke.LevelBraidQuotient.jonesWenzlIdempotents N K (m + 1)).2 := by
  have h1 : b * (Hecke.levelRoot N K ^ (1 + N)) ^ 2 = (Hecke.levelSqrt N K : ℂ) ^ 2 := by
    have h0 : Hecke.levelRoot N K ^ N = (Hecke.levelSqrt N K : ℂ) := Hecke.exp_levelRoot_pow N K hN
    rw [← h0]
    linear_combination (Hecke.levelRoot N K ^ N) ^ 2 * hb
  have h2 : ∀ π, φ (standardBasis a b (m + 1) π) =
      Hecke.LevelBraidQuotient.ofBraid N K (Hecke.positivePermBraid π) := by
    intro π
    rw [standardBasis_eq_permBraid]
    refine (map_permBraid (StandardForms.JimboHecke.braidRel_T a b) (MonoidHomClass.toMonoidHom φ) π).trans ?_
    refine Eq.trans ?_ (map_permBraid (Braid.braidRel_σ m) (Hecke.LevelBraidQuotient.ofBraid N K) π).symm
    congr 1
    exact funext hφ
  rw [heckeSymmetrizer, h1, sum_pow_invCount, QuantumGroup.prod_sum_sq_pow, Ring.inverse_eq_inv', map_smul,
    map_sum]
  simp only [map_smul, h2]
  rw [mul_inv_rev, ← inv_pow, ← Units.val_inv_eq_inv_val]
  rfl

end Published2.HeckeSymmetrizerSanity
