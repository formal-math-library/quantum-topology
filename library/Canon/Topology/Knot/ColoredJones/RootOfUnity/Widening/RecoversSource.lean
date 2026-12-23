import Canon.Topology.Knot.ColoredJones.RootOfUnity.Sanity


noncomputable section
open Finset QuantumSl2 ColoredJones
open scoped Kronecker
namespace ColoredJones.RootOfUnity.Sanity

theorem matrixW_inv (N : ℕ) (hN : 1 ≤ N) :
    (matrixW N)⁻¹ =
      (N : ℂ)⁻¹ • Matrix.of fun i j : Fin N => ((halfRoot N : ℂ)⁻¹) ^ (2 * (i : ℕ) * j) := by
  have hq : IsPrimitiveRoot ((halfRoot N : ℂ) ^ 2) N := by
    convert Complex.isPrimitiveRoot_exp N (by omega) using 1
    rw [show (halfRoot N : ℂ) = Complex.exp (1 * Real.pi * Complex.I / N) from rfl,
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hs : (halfRoot N : ℂ) ≠ 0 := Units.ne_zero _
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, matrixW, Matrix.vandermonde_apply,
    Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  set x : ℂ := (halfRoot N : ℂ) ^ 2 with hx
  clear_value x
  have hterm : ∀ g : Fin N, ((halfRoot N : ℂ) ^ (2 * (i : ℕ))) ^ (g : ℕ) *
      ((halfRoot N : ℂ)⁻¹) ^ (2 * (g : ℕ) * j) = (x ^ (i : ℕ) * (x ^ (j : ℕ))⁻¹) ^ (g : ℕ) := by
    intro g
    rw [hx, mul_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, inv_pow, ← pow_mul]
    congr 2 <;> ring_nf
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun g => (x ^ (i : ℕ) * (x ^ (j : ℕ))⁻¹) ^ g) N]
  have hx0 : x ≠ 0 := by rw [hx]; exact pow_ne_zero _ hs
  split_ifs with h
  · subst h
    rw [mul_inv_cancel₀ (pow_ne_zero _ hx0)]
    simp [hN0]
  · have hy : x ^ (i : ℕ) * (x ^ (j : ℕ))⁻¹ ≠ 1 := by
      intro h1
      apply h
      have : x ^ (i : ℕ) = x ^ (j : ℕ) := by
        rw [mul_inv_eq_one₀ (pow_ne_zero _ hx0)] at h1
        exact h1
      exact Fin.ext (hq.pow_inj i.isLt j.isLt this)
    have hyN : (x ^ (i : ℕ) * (x ^ (j : ℕ))⁻¹) ^ N = 1 := by
      have hxN : x ^ N = 1 := hq.pow_eq_one
      rw [mul_pow, inv_pow, pow_right_comm x (i : ℕ) N, pow_right_comm x (j : ℕ) N, hxN,
        one_pow, one_pow, inv_one, one_mul]
    rw [geom_sum_eq hy N, hyN]
    simp

theorem matrixD_inv (N : ℕ) :
    (matrixD N)⁻¹ =
      Matrix.diagonal fun i : Fin N => ((halfRoot N : ℂ)⁻¹) ^ ((N - 1) * (i : ℕ)) := by
  have hs : (halfRoot N : ℂ) ≠ 0 := Units.ne_zero _
  refine Matrix.inv_eq_right_inv ?_
  rw [matrixD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hs)]

theorem transformRMatrix_apply (N : ℕ) (hN : 1 ≤ N)
    (R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (a b c d : Fin N) :
    (N : ℂ) ^ 2 * transformRMatrix N R (c, d) (a, b) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (halfRoot N : ℂ) ^ (2 * (a : ℕ) * k + 2 * (b : ℕ) * l + (N - 1) * (l : ℕ)) *
          ((halfRoot N : ℂ)⁻¹) ^ (2 * (c : ℕ) * i + 2 * (d : ℕ) * j + (N - 1) * (j : ℕ)) *
          R (i, j) (k, l) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [transformRMatrix, matrixW_inv N hN, matrixD_inv N, matrixD, ← Matrix.diagonal_one,
    Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.of_apply,
    matrixW, Matrix.vandermonde_apply, smul_eq_mul, one_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  field_simp
  ring

theorem transformedJonesRMatrix_apply (N : ℕ) (hN : 1 ≤ N) (a b c d : Fin N) :
    (N : ℂ) ^ 2 * transformedJonesRMatrix N (c, d) (a, b) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (halfRoot N : ℂ) ^ (2 * (a : ℕ) * k + 2 * (b : ℕ) * l + (N - 1) * (l : ℕ)) *
          ((halfRoot N : ℂ)⁻¹) ^ (2 * (c : ℕ) * i + 2 * (d : ℕ) * j + (N - 1) * (j : ℕ)) *
          jonesRMatrix N (i, j) (k, l) :=
  transformRMatrix_apply N hN (jonesRMatrix N) a b c d

end ColoredJones.RootOfUnity.Sanity
end
