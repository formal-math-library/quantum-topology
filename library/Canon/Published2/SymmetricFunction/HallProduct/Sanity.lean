import Canon.Lemmas.Links2.SymmetricFunction.Families
import Canon.Lemmas.SymmetricFunction.MacdonaldPairing
import Canon.Published2.SymmetricFunction.HallProduct

/-!
# Tests for the scalar product of symmetric functions

The product is symmetric and linear.  Products of power sums are orthogonal, with the known squares,
and the products of Schur functions are orthonormal.  For one family of variables it is the product
of Macdonald with equal parameters.
-/

namespace Published2.SymmetricFunction.HallProductTests

open MvPolynomial _root_.SymmetricFunction

variable {ι K : Type*}

/-- The product of two symmetric functions is symmetric. -/
theorem hallProduct_comm [CommSemiring K] (F G : MvPolynomial (ι × ℕ) K) :
    hallProduct F (G : MvPowerSeries (ι × ℕ) K) = hallProduct G F := by
  classical
  have h (F G : MvPolynomial (ι × ℕ) K) : hallProduct F (G : MvPowerSeries (ι × ℕ) K) =
      ∑ n ∈ F.support ∪ G.support,
        F.coeff n * G.coeff n * (n.prod fun p e => (p.2 + 1) ^ e * e.factorial : ℕ) := by
    refine (Finset.sum_subset Finset.subset_union_left fun n _ hn => ?_).trans
      (Finset.sum_congr rfl fun n _ => by rw [coeff_coe])
    rw [notMem_support_iff.1 hn, zero_mul, zero_mul]
  rw [h, h, Finset.union_comm]
  exact Finset.sum_congr rfl fun n _ => by rw [mul_comm (F.coeff n)]

/-- The product is additive and homogeneous. -/
theorem hallProduct_linear [CommSemiring K] (F : MvPolynomial (ι × ℕ) K)
    (G H : MvPowerSeries (ι × ℕ) K) (c : K) :
    hallProduct F (G + c • H) = hallProduct F G + c * hallProduct F H := by
  simp only [hallProduct, map_add, MvPowerSeries.coeff_smul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => by ring

/-- Different products of power sums are orthogonal. -/
theorem hallProduct_of_ne [CommSemiring K] {n m : ι × ℕ →₀ ℕ} (h : n ≠ m) :
    hallProduct (monomial n (1 : K)) (monomial m (1 : K) : MvPolynomial (ι × ℕ) K) = 0 := by
  classical
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hr), coeff_coe, coeff_monomial n m,
    if_neg h.symm, mul_zero, zero_mul]

/-- The square of a product of power sums. -/
private lemma hallProduct_self (n : ι × ℕ →₀ ℕ) :
    hallProduct (monomial n (1 : ℚ)) (monomial n (1 : ℚ) : MvPolynomial (ι × ℕ) ℚ) =
      (n.prod fun p e => (p.2 + 1) ^ e * e.factorial : ℕ) := by
  classical
  rw [hallProduct, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_coe,
    coeff_monomial, if_pos rfl, one_mul, one_mul]

/-- `⟨p₁² p₃, p₁² p₃⟩ = 6` and `⟨p₂², p₂²⟩ = 8`. -/
theorem hallProduct_powerSum (i : ι) :
    hallProduct (X (i, 0) ^ 2 * X (i, 2) : MvPolynomial (ι × ℕ) ℚ)
        (X (i, 0) ^ 2 * X (i, 2) : MvPolynomial (ι × ℕ) ℚ) = 6 ∧
      hallProduct (X (i, 1) ^ 2 : MvPolynomial (ι × ℕ) ℚ)
        (X (i, 1) ^ 2 : MvPolynomial (ι × ℕ) ℚ) = 8 := by
  constructor
  · rw [X_pow_eq_monomial, X, monomial_mul, one_mul, hallProduct_self,
      Finsupp.prod_add_index_of_disjoint, Finsupp.prod_single_index, Finsupp.prod_single_index]
    · norm_num [Nat.factorial]
    · simp
    · simp
    · refine Finset.disjoint_of_subset_left Finsupp.support_single_subset ?_
      refine Finset.disjoint_of_subset_right Finsupp.support_single_subset ?_
      simp
  · rw [X_pow_eq_monomial, hallProduct_self, Finsupp.prod_single_index]
    · norm_num [Nat.factorial]
    · simp

/-- The products of Schur functions are orthonormal. -/
theorem hallProduct_schur {k : ℕ} [CommRing K] [Algebra ℚ K] (A B : Fin k → YoungDiagram)
    [Decidable (A = B)] :
    hallProduct (∏ i, specializePowerSum (fun j => X (i, j - 1)) (schur ℚ (A i)) :
        MvPolynomial (Fin k × ℕ) K)
      (∏ i, specializePowerSum (fun j => X (i, j - 1)) (schur ℚ (B i)) :
        MvPolynomial (Fin k × ℕ) K) = if A = B then 1 else 0 :=
  hallProduct_schur_schur A B

/-- For one family of variables the product is the product of Macdonald with equal parameters. -/
theorem hallProduct_eq_schurPairing [Field K] [CharZero K] {t : K} (ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1)
    (A B : YoungDiagram) :
    hallProduct (specializePowerSum (fun j => (X (0, j - 1) : MvPolynomial (Fin 1 × ℕ) K))
        (schur ℚ A))
      (specializePowerSum (fun j => (X (0, j - 1) : MvPolynomial (Fin 1 × ℕ) K)) (schur ℚ B)) =
        schurPairing t t A B := by
  classical
  have h := hallProduct_schur (K := K) (fun _ : Fin 1 => A) fun _ => B
  simp only [Fin.prod_univ_one] at h
  rw [h, schurPairing_self ht]
  exact if_congr ⟨fun h => congrFun h 0, fun h => h ▸ rfl⟩ rfl rfl

end Published2.SymmetricFunction.HallProductTests
