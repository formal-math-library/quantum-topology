/-
Tests for the Gram matrix of the simple coroots.
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Canon.Published3.RootSystem.CorootGram
import Canon.QuantumGroup.UhRMatrix
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.RootSystem.CartanDet

/-!
# Tests for `Published3.corootGram`

The matrix is symmetric, its diagonal entries are `2 / d_i`, and it is the matrix of the products
`(α_i, α_j)` with both roots divided by their symmetrizers.  The form that it defines is invariant
under the simple reflections of the coroots.  In finite type its inverse is the matrix of the
exponent of the Cartan part of the universal R-matrix.  In type `A` it is the Cartan matrix; in type
`B₂` it is neither that nor the symmetrized Cartan matrix.
-/

namespace Published3.CorootGramSanity

open QuantumGroup

variable {I : Type*} (C : CartanDatum I)

/-- The product of two simple coroots does not depend on their order. -/
theorem corootGram_comm (i j : I) : corootGram C i j = corootGram C j i := by
  have hi : (C.d i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have hj : (C.d j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos j).ne'
  have h : (C.d i : ℚ) * C.cartan i j = C.d j * C.cartan j i := by exact_mod_cast C.symm i j
  change (C.cartan i j : ℚ) / C.d j = C.cartan j i / C.d i
  rw [div_eq_div_iff hj hi]
  linear_combination h

/-- The square length of the simple coroot `α_i^∨` is `2 / d_i`: a long root has a short coroot. -/
theorem corootGram_self (i : I) : corootGram C i i = 2 / C.d i := by
  change (C.cartan i i : ℚ) / C.d i = _
  rw [C.cartan_diag, Int.cast_ofNat]

/-- The simple root `α_i` corresponds to `d_i α_i^∨`: the products of the roots are those of these
multiples of the coroots. -/
theorem d_mul_corootGram_mul_d (i j : I) :
    C.d i * corootGram C i j * C.d j = (C.pairing i j : ℚ) := by
  have hj : (C.d j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos j).ne'
  change C.d i * ((C.cartan i j : ℚ) / C.d j) * C.d j = ((C.d i * C.cartan i j : ℤ) : ℚ)
  rw [mul_assoc, div_mul_cancel₀ _ hj]
  push_cast
  rfl

/-- The form is invariant under the simple reflection `s_k`, which sends `α_i^∨` to
`α_i^∨ - a_ik α_k^∨`. -/
theorem corootGram_reflection (i j k : I) :
    corootGram C i j - C.cartan j k * corootGram C i k - C.cartan i k * corootGram C k j +
      C.cartan i k * C.cartan j k * corootGram C k k = corootGram C i j := by
  rw [corootGram_comm C k j, corootGram_self]
  change _ - (C.cartan j k : ℚ) * ((C.cartan i k : ℚ) / C.d k) -
    (C.cartan i k : ℚ) * ((C.cartan j k : ℚ) / C.d k) + _ = _
  ring

/-- In finite type the inverse matrix has the entries `d_i c_ij d_j`, with `(c_ij)` the inverse of
the matrix of the products of the simple roots.  These are the coefficients of the `H_i ⊗ H_j` in
the exponent of the Cartan part `UhB.diagonalPart` of the universal R-matrix. -/
theorem corootGram_inv [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) (i j : I) :
    (corootGram C)⁻¹ i j = C.d i * UhB.rMatrix.invPairing C i j * C.d j := by
  have hd : ∀ i, (C.d i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have hP : IsUnit (Matrix.of fun i j => (C.pairing i j : ℚ)).det := by
    have h : (Matrix.of fun i j => (C.pairing i j : ℚ)).det = ((Matrix.of C.pairing).det : ℤ) := by
      rw [Int.cast_det]
      rfl
    rw [h, isUnit_iff_ne_zero, Int.cast_ne_zero]
    exact hC.det_pairing_ne_zero
  have h1 : corootGram C * Matrix.of (fun i j => C.d i * UhB.rMatrix.invPairing C i j * C.d j) =
      1 := by
    ext a b
    have h2 := congrFun (congrFun (Matrix.mul_nonsing_inv _ hP) a) b
    rw [Matrix.mul_apply] at h2 ⊢
    have h3 : ∀ k, corootGram C a k * (C.d k * UhB.rMatrix.invPairing C k b * C.d b) =
        (C.pairing a k : ℚ) * UhB.rMatrix.invPairing C k b * (C.d b / C.d a) := fun k => by
      rw [← d_mul_corootGram_mul_d]
      field_simp [hd a]
    simp only [Matrix.of_apply, h3, ← Finset.sum_mul]
    rw [show ∑ k, (C.pairing a k : ℚ) * UhB.rMatrix.invPairing C k b =
      (1 : Matrix I I ℚ) a b from h2]
    rcases eq_or_ne a b with rfl | hab
    · rw [Matrix.one_apply_eq, one_mul, div_self (hd a)]
    · rw [Matrix.one_apply_ne hab, zero_mul]
  rw [Matrix.inv_eq_right_inv h1, Matrix.of_apply]

/-- In type `A_n` the Gram matrix is the Cartan matrix. -/
theorem corootGram_typeA (n : ℕ) (i j : Fin n) :
    corootGram (CartanDatum.typeA n) i j = CartanMatrix.A n i j :=
  div_one _

/-- In type `B₂`, whose first simple root is short, the coroots have the square lengths `2` and `1`
and the product `-1`. -/
theorem corootGram_typeB2 : corootGram CartanDatum.typeB2 = !![2, -1; -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [corootGram, CartanDatum.typeB2, CartanMatrix.B]

end Published3.CorootGramSanity
