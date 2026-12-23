/-
Tests for the R-matrix of quantum gl_N.
-/
import Canon.QuantumGroup.GlRMatrix
import Canon.Hopf.FRT.Classical.RMatrix
import Canon.Lemmas.QuantumGroup.GlRMatrixHecke
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Canon.Lemmas.Links2.QuantumMatrix.JimboCommute
import Canon.Lemmas.QuantumGroup.Hopf

/-!
# Tests for the R-matrix of quantum `gl_N`

Its three kinds of nonzero entries, its inverse `R(q⁻¹)`, the Yang–Baxter equation and the Hecke
relation of the braiding for every `N`, its agreement with the matrix of type `A` of the classical
series, and the coproduct for which the flip followed by `R` is a map of representations.
-/

namespace QuantumGroup.GlRMatrixSanity

open Matrix
open scoped TensorProduct

open scoped Kronecker

variable {k : Type*} [CommRing k] (q : kˣ)

/-- The four diagonal entries and the one entry off the diagonal for `N = 2`. -/
theorem two :
    glRMatrix q 2 (0, 0) (0, 0) = q ∧ glRMatrix q 2 (0, 1) (0, 1) = 1 ∧
      glRMatrix q 2 (1, 0) (1, 0) = 1 ∧ glRMatrix q 2 (1, 1) (1, 1) = q ∧
      glRMatrix q 2 (1, 0) (0, 1) = (q : k) - ↑q⁻¹ ∧ glRMatrix q 2 (0, 1) (1, 0) = 0 := by
  simp [glRMatrix]

/-- At `q = 1` the matrix is the identity. -/
theorem one (N : ℕ) : glRMatrix (1 : kˣ) N = 1 := by
  ext x y
  simp [glRMatrix, one_apply, eq_comm]

/-- The inverse of `R(q)` is `R(q⁻¹)`, for `N = 2`. -/
theorem mul_inv_two : glRMatrix q 2 * glRMatrix q⁻¹ 2 = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [glRMatrix, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, one_apply]

/-- Every pair `i < j` has the entry `q - q⁻¹` below the diagonal and none above it, however far
apart `i` and `j` are. -/
theorem off_diagonal (N : ℕ) (i j : Fin N) (h : i < j) :
    glRMatrix q N (j, i) (i, j) = (q : k) - ↑q⁻¹ ∧ glRMatrix q N (i, j) (j, i) = 0 := by
  simp [glRMatrix, h, h.ne, h.ne', h.not_gt]

/-- The Yang–Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` for every `N`, in entries. -/
theorem yangBaxter (N : ℕ) (a b c a' b' c' : Fin N) :
    ∑ x, ∑ y, ∑ z, glRMatrix q N (a, b) (x, y) * glRMatrix q N (x, c) (a', z) *
        glRMatrix q N (y, z) (b', c') =
      ∑ x, ∑ y, ∑ z, glRMatrix q N (b, c) (y, z) * glRMatrix q N (a, z) (x, c') *
        glRMatrix q N (x, y) (a', b') := by
  have h := congrFun₂ (glRMatrix_yangBaxter q (N := N)) (a, b, c) (a', b', c')
  simp only [leg12, leg13, leg23, mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul,
    mul_ite, zero_mul, mul_zero, Finset.sum_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  refine Eq.trans ?_ h
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_comm

/-- The braiding `R` followed by the flip satisfies the Hecke relation
`(P R - q) (P R + q⁻¹) = 0` for every `N`. -/
theorem hecke (N : ℕ) :
    ((glRMatrix q N).submatrix Prod.swap id - (q : k) • 1) *
      ((glRMatrix q N).submatrix Prod.swap id + (↑q⁻¹ : k) • 1) = 0 :=
  glRMatrix_hecke q

/-- Let `b` follow `a`, let `E e_b = e_a`, and let `K` be `q` on `e_a`, `q⁻¹` on `e_b` and `1` on
the other basis vectors. The flip followed by `R` commutes with `Δ E = E ⊗ K + 1 ⊗ E`. -/
theorem commute_raising {N : ℕ} (a b : Fin N) (hab : b.1 = a.1 + 1) :
    Commute ((glRMatrix q N).submatrix id Prod.swap)
      (single a b (1 : k) ⊗ₖ
          diagonal (fun i => if i = a then (q : k) else if i = b then ↑q⁻¹ else 1) +
        (1 : Matrix (Fin N) (Fin N) k) ⊗ₖ single a b (1 : k)) := by
  refine Matrix.ext fun ⟨r, s⟩ ⟨x, y⟩ => ?_
  have hq : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
  simp only [mul_apply, Matrix.add_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    submatrix_apply, id, Prod.swap, single_apply, diagonal_apply, one_apply, mul_add, add_mul,
    Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  simp only [glRMatrix, of_apply, Prod.mk.injEq, Fin.lt_def, Fin.ext_iff, hab]
  by_cases h1 : a.1 + 1 = x <;> by_cases h2 : a.1 + 1 = y <;> by_cases h3 : a.1 = r <;>
    by_cases h4 : a.1 = s <;> grind (splits := 30)

/-- With `F e_a = e_b` and `K` as in `commute_raising`, the flip followed by `R` commutes with
`Δ F = F ⊗ 1 + K⁻¹ ⊗ F`. -/
theorem commute_lowering {N : ℕ} (a b : Fin N) (hab : b.1 = a.1 + 1) :
    Commute ((glRMatrix q N).submatrix id Prod.swap)
      (single b a (1 : k) ⊗ₖ (1 : Matrix (Fin N) (Fin N) k) +
        diagonal (fun i => if i = a then (↑q⁻¹ : k) else if i = b then ↑q else 1) ⊗ₖ
          single b a (1 : k)) := by
  refine Matrix.ext fun ⟨r, s⟩ ⟨x, y⟩ => ?_
  have hq : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
  simp only [mul_apply, Matrix.add_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    submatrix_apply, id, Prod.swap, single_apply, diagonal_apply, one_apply, mul_add, add_mul,
    Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  simp only [glRMatrix, of_apply, Prod.mk.injEq, Fin.lt_def, Fin.ext_iff, hab]
  by_cases h1 : a.1 + 1 = r <;> by_cases h2 : a.1 + 1 = s <;> by_cases h3 : a.1 = x <;>
    by_cases h4 : a.1 = y <;> grind (splits := 30)

/-- Over a field it is the matrix of type `A` of the classical series. -/
theorem eq_classicalSeries {K : Type*} [Field K] (t : Kˣ) (N : ℕ) :
    glRMatrix t N = ClassicalSeries.rMatrix ClassicalSeries.A N t := by
  ext x y
  have h : (y = x) ↔ (y.1 = x.1 ∧ y.2 = x.2) := Prod.ext_iff
  simp only [glRMatrix, ClassicalSeries.rMatrix, ClassicalSeries.scale, pow_one, Matrix.of_apply,
    h, ne_eq, not_true_eq_false, false_and, if_false, sub_zero]
  rfl

/-- The inverse of `R(q)` is `R(q⁻¹)`, for every `N`. -/
theorem mul_inv (N : ℕ) : glRMatrix q N * glRMatrix q⁻¹ N = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [glRMatrix, mul_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, inv_inv, one_apply]
  by_cases hab : b < a
  · rw [Finset.sum_eq_single (b, a)]
    · simp only [hab, and_self, if_true, Prod.mk.injEq]
      have h1 : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
      have h2 : (↑q⁻¹ : k) * (q : k) = 1 := q.inv_mul
      split_ifs <;> grind
    · intro z _ hz
      rw [if_neg]
      rintro ⟨_, h1, h2⟩
      exact hz (Prod.ext h1.symm h2)
    · simp
  · rw [Finset.sum_eq_zero]
    · simp only [add_zero, Prod.mk.injEq]
      have h1 : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
      have h2 : (↑q⁻¹ : k) * (q : k) = 1 := q.inv_mul
      split_ifs <;> grind
    · intro z _
      rw [if_neg]
      rintro ⟨h0, h1, h2⟩
      exact hab (h1.symm ▸ h0)

/-- The operator `R P` on `k^N ⊗ k^N`, for the flip `P`: first the flip, then `R`. -/
noncomputable def flipThenR (N : ℕ) : Module.End k ((Fin N → k) ⊗[k] (Fin N → k)) :=
  let b := (Pi.basisFun k (Fin N)).tensorProduct (Pi.basisFun k (Fin N))
  toLin b b ((glRMatrix q N).submatrix id Prod.swap)

/-- The flip followed by `R` is Jimbo's R-matrix. -/
theorem flipThenR_eq (N : ℕ) : flipThenR q N = jimboRMatrix q N := by
  refine Module.Basis.ext ((Pi.basisFun k (Fin N)).tensorProduct (Pi.basisFun k (Fin N))) ?_
  rintro ⟨a, b⟩
  have e : ∀ c d : Fin N, glRMatrix q N (c, d) (b, a) =
      (if c = b then if d = a then (if a = b then (q : k) else 1) else 0 else 0) +
        if c = a then if d = b then (if b < a then (q : k) - ↑q⁻¹ else 0) else 0 else 0 :=
    fun c d => by
      simp only [glRMatrix, of_apply, Prod.mk.injEq]
      grind
  rw [flipThenR, toLin_self, jimboRMatrix, Module.Basis.constr_basis, Fintype.sum_prod_type]
  simp only [submatrix_apply, id_eq, Prod.swap_prod_mk, e, Module.Basis.tensorProduct_apply]
  rcases eq_or_ne a b with rfl | h <;> simp [*, add_smul, Finset.sum_add_distrib]

/-- **The coproduct that it belongs to**: the flip followed by `R` commutes with the action of
`U_q(gl_N)` on the square of the vector representation through `Δ E = E ⊗ K + 1 ⊗ E`. -/
theorem commute_flipThenR {K : Type*} [Field K] {t : Kˣ} (ht : t ^ 2 ≠ 1) (N : ℕ) :
    (∀ i, Coalgebra.comul (R := K) (Uq.E K t (glLattice N) i) =
      Uq.E K t (glLattice N) i ⊗ₜ[K] Uq.K K t (glLattice N) ((glLattice N).root i) +
        1 ⊗ₜ[K] Uq.E K t (glLattice N) i) ∧
    ∀ u, Commute (flipThenR t N) (Hopf.tensorRep (glVectorRep t N ht) (glVectorRep t N ht) u) :=
  ⟨fun i => Uq.comul_E i, fun u => by
    rw [flipThenR_eq]
    exact Published2.QuantumMatrix.commute_jimboRMatrix_tensorRep ht u⟩

end QuantumGroup.GlRMatrixSanity
