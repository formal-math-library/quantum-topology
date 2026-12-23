/-
Tests for the coefficients of MacMahon's master theorem.
-/
import Canon.Lemmas.Matrix.MacMahonTriangular
import Canon.Published2.MacMahon
import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Tests for the coefficients of MacMahon's master theorem

The master theorem itself, the exponents `1, …, 1`, which give the permanent, diagonal matrices
and a matrix of size two.
-/

namespace Published2.MacMahon.Sanity

open MvPolynomial

section Values

variable {n R : Type*} [Fintype n] [CommRing R]

/-- Agreement. The coefficient is the diagonal entry at the monomial with exponents `e` of the
substitution of the variables by the linear forms of the rows. -/
theorem coefficient_eq_symCoeff (A : Matrix n n R) (e : n →₀ ℕ) :
    coefficient A e = A.symCoeff e := by
  simp_rw [coefficient, Matrix.symCoeff, Matrix.toMvPolynomial_eq_sum_C_mul_X]

variable [DecidableEq n]

/-- Property. **MacMahon's master theorem.**  The sum of the monomials with the coefficients of
`A`, sorted by total degree, is the inverse of `det (1 - X A)` for the diagonal matrix `X` of the
variables. -/
theorem master (A : Matrix n n R) :
    PowerSeries.mk (fun k => ∑ e ∈ Finset.univ.finsuppAntidiag k, monomial e (coefficient A e)) *
      ((Matrix.diagonal X * A.map C).charpolyRev : PowerSeries (MvPolynomial n R)) = 1 := by
  rw [← Matrix.mk_symTrace_mul_charpolyRev (Matrix.diagonal X * A.map C)]
  congr 2
  funext k
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.symCoeff_diagonal_mul, Matrix.symCoeff_map, ← coefficient_eq_symCoeff, monomial_eq,
    mul_comm, Finsupp.prod_fintype _ _ fun _ => pow_zero _]

/-- Property. The coefficient of a diagonal matrix is the product of the powers of its entries. -/
theorem coefficient_diagonal (d : n → R) (e : n →₀ ℕ) :
    coefficient (Matrix.diagonal d) e = ∏ i, d i ^ e i := by
  have h : ∀ i, ∑ j, C (Matrix.diagonal d i j) * X j = C (d i) * (X i : MvPolynomial n R) := by
    intro i
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne' _ hj, C_0, zero_mul])
      (fun hi => absurd (Finset.mem_univ i) hi), Matrix.diagonal_apply_eq]
  have h' : ∏ i, (C (d i) * (X i : MvPolynomial n R)) ^ e i =
      monomial e (∏ i, d i ^ e i) := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← C_pow, ← map_prod]
    rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp_rw [coefficient, h, h', coeff_monomial, if_pos]

/-- Property. For the exponents `1, …, 1` the coefficient is the permanent. -/
theorem coefficient_one (A : Matrix n n R) :
    coefficient A (Finsupp.equivFunOnFinite.symm 1) = A.permanent := by
  have h : ∀ p : n → n, (∏ i, C (A i (p i)) * (X (p i) : MvPolynomial n R)).coeff
      (Finsupp.equivFunOnFinite.symm 1) = if Function.Bijective p then ∏ i, A i (p i) else 0 := by
    intro p
    simp_rw [C_mul_X_eq_monomial, ← monomial_sum_prod, coeff_monomial]
    congr 1
    rw [eq_iff_iff, Finsupp.ext_iff, Function.bijective_iff_existsUnique]
    refine forall_congr' fun j => ?_
    simp [Finsupp.single_apply, Finset.card_eq_one, Finset.eq_singleton_iff_unique_mem,
      ExistsUnique]
  simp_rw [coefficient, Finsupp.equivFunOnFinite_symm_apply_apply, Pi.one_apply, pow_one,
    Finset.prod_univ_sum, Fintype.piFinset_univ, coeff_sum, h]
  rw [← Finset.sum_filter, ← Matrix.permanent_transpose, Matrix.permanent]
  exact (Finset.sum_bij (fun (σ : Equiv.Perm n) _ => ⇑σ) (fun σ _ => by simp)
    (fun _ _ _ _ h => DFunLike.coe_injective h)
    (fun p hp => ⟨Equiv.ofBijective p (by simpa using hp), by simp, rfl⟩) fun _ _ => rfl).symm

end Values

/-- Value. A matrix of size two with the exponents `2, 1`. -/
theorem coefficient_two (a b c d : ℤ) :
    coefficient !![a, b; c, d] (Finsupp.equivFunOnFinite.symm ![2, 1]) =
      a ^ 2 * d + 2 * a * b * c := by
  have h : ∏ i, (∑ j, C (!![a, b; c, d] i j) * X j) ^
      (Finsupp.equivFunOnFinite.symm ![2, 1] : Fin 2 →₀ ℕ) i =
      monomial (Finsupp.equivFunOnFinite.symm ![3, 0]) (a ^ 2 * c) +
      monomial (Finsupp.equivFunOnFinite.symm ![2, 1]) (a ^ 2 * d + 2 * a * b * c) +
      monomial (Finsupp.equivFunOnFinite.symm ![1, 2]) (2 * a * b * d + b ^ 2 * c) +
      monomial (Finsupp.equivFunOnFinite.symm ![0, 3]) (b ^ 2 * d) := by
    simp [monomial_eq, Finsupp.prod_fintype]
    ring
  rw [coefficient, h]
  simp [coeff_monomial]

end Published2.MacMahon.Sanity
