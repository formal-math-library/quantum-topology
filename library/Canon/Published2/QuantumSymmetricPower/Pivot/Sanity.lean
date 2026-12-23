/-
Tests for the pivotal element on the quantum symmetric powers.
-/
import Canon.Lemmas.Links2.QuantumSymmetricPower.Closure
import Canon.Lemmas.Links2.QuantumSymmetricPower.Intertwiners
import Canon.Lemmas.Links2.QuantumSymmetricPower.Pivot
import Canon.Published2.QuantumSymmetricPower.Pivot

/-!
# Tests for the pivotal element on the quantum symmetric powers

* The values on monomials, and the quantum dimension, a Gaussian binomial coefficient.
* Conjugation by the inverse is the square of the antipode.
* Closing the first strand of Jimbo's R-matrix gives a scalar.
-/

namespace Published2.QuantumSymmetricPower.Pivot.Sanity

open QuantumGroup TensorProduct

variable {k : Type*} [Field k] (q : kˣ) (N n : ℕ) (hq : q ^ 2 ≠ 1)

/-- Property. The value on a monomial. -/
theorem pivot_single (a : Finset.finAntidiagonal N n) :
    pivot q N n hq (Finsupp.single a 1) =
      ((q ^ (-∑ i, ((N : ℤ) - 1 - 2 * i) * a.1 i) : kˣ) : k) • Finsupp.single a 1 := by
  rw [pivot_eq_torus, torus_single, Finsupp.smul_single, smul_eq_mul, mul_one, one_mul]
  simp only [neg_mul, Finset.sum_neg_distrib]

/-- Example. For `N = 2` the monomial `x_1^a x_2^b` is scaled by `q ^ (b - a)`. -/
theorem pivot_two (a b : ℕ) :
    pivot q 2 (a + b) hq (Finsupp.single ⟨![a, b], by simp⟩ 1) =
      ((q ^ ((b : ℤ) - a) : kˣ) : k) • Finsupp.single ⟨![a, b], by simp⟩ 1 := by
  rw [pivot_single]
  congr 3
  simp [Fin.sum_univ_two]
  ring

/-- Property. The trace is the quantum dimension, the Gaussian binomial coefficient
`[N + n - 1 over n]`. -/
theorem trace_pivot : LinearMap.trace k (Finset.finAntidiagonal N n →₀ k) (pivot q N n hq) =
    qBinomial q (N + n - 1) n := by
  let b : Module.Basis (Finset.finAntidiagonal N n) k _ := Finsupp.basisSingleOne
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace, ← sum_pivot]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (Finset.sum_coe_sort _ _)
  simp [b, LinearMap.toMatrix_apply, pivot_eq_torus, torus_apply]

/-- Property. The operator commutes past the square of the antipode: the quantum trace
`x ↦ Tr (ρ(x) pivot)` is invariant under the adjoint action. -/
theorem comp_pivot (x : Uq k q (RootDatum.rootLattice (glCartan N))) :
    pivot q N n hq * slRep q N n hq (HopfAlgebra.antipode k (HopfAlgebra.antipode k x)) =
      slRep q N n hq x * pivot q N n hq := by
  rw [Export.Uq.antipode_antipode_eq_conj (μ := (glCartan N).twoRho)
    (Export.pairing_twoRho (CartanDatum.isFiniteType_typeA _)), pivot, ← map_mul, ← map_mul,
    ← mul_assoc, ← mul_assoc, Uq.K_neg_mul_K, one_mul]

/-- Property. Closing the first strand of Jimbo's R-matrix on the vector representation gives the
scalar `q ^ N`. -/
theorem close_jimboRMatrix (v : Fin N → k) (φ : Module.Dual k (Fin N → k)) :
    LinearMap.trace k (Fin N → k) ((TensorProduct.rid k _).toLinearMap ∘ₗ LinearMap.lTensor _ φ ∘ₗ
      jimboRMatrix q N ∘ₗ (TensorProduct.mk k _ _).flip v ∘ₗ
        vectorEquiv.symm.toLinearMap ∘ₗ pivot q N 1 hq ∘ₗ vectorEquiv.toLinearMap) =
      ((q ^ N : kˣ) : k) * φ v := by
  have h : ∀ i, (vectorEquiv.symm (pivot q N 1 hq (vectorEquiv (Pi.single i 1))) : Fin N → k) =
      ((q ^ (2 * (i : ℤ) + 1 - N) : kˣ) : k) • Pi.single i 1 := fun i => by
    rw [vectorEquiv_single, pivot_single, map_smul, ← vectorEquiv_single,
      LinearEquiv.symm_apply_apply]
    congr 3
    simp [var, Pi.single_apply]
    ring
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin N)), Matrix.trace]
  simpa [h] using DFunLike.congr_fun (sum_close_jimboRMatrix q N φ) v

end Published2.QuantumSymmetricPower.Pivot.Sanity
