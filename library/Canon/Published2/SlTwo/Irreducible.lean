/-
The irreducible representations of the Lie algebra sl(2), by matrices.
-/
import Mathlib.Algebra.Lie.Classical

/-!
# The irreducible representations of `sl(2)`

For every `n` the Lie algebra `sl(2)` has a representation of dimension `n + 1` with the highest
weight `n`. Over a field of characteristic zero it is irreducible, and up to isomorphism there are
no other irreducible representations of finite dimension.

## Main definitions

* `Published2.SlTwo.irreducible n`: the irreducible representation with the highest weight `n`.
-/

namespace Published2.SlTwo

open LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The matrix of `h`, the diagonal matrix with the entries `n - 2 k`. -/
def weightMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.diagonal fun k => n - 2 * k

/-- The matrix of `e`, with the entries `n + 1 - k` above the diagonal. -/
def raisingMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i k => if (i : ℕ) + 1 = k then (n + 1 - k : R) else 0

/-- The matrix of `f`, with the entries `k + 1` below the diagonal. -/
def loweringMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i k => if (k : ℕ) + 1 = i then (k + 1 : R) else 0

/-- `[h, e] = 2 e`. -/
theorem lie_weightMatrix_raisingMatrix :
    ⁅weightMatrix R n, raisingMatrix R n⁆ = (2 : R) • raisingMatrix R n := by
  ext i k
  simp only [LieRing.of_associative_ring_bracket, weightMatrix, raisingMatrix, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with hik
  · rw [← hik]
    push_cast
    ring
  · simp

/-- `[h, f] = -2 f`. -/
theorem lie_weightMatrix_loweringMatrix :
    ⁅weightMatrix R n, loweringMatrix R n⁆ = (-2 : R) • loweringMatrix R n := by
  ext i k
  simp only [LieRing.of_associative_ring_bracket, weightMatrix, loweringMatrix, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with hik
  · rw [← hik]
    push_cast
    ring
  · simp

variable {R n} in
/-- A sum over the indices `j` with one term. -/
theorem sum_ite_val {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ → M) :
    ∑ j : Fin n, (if m = j then g j else 0) = if m < n then g m else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if m = j then g j else 0), Finset.sum_ite_eq]
  simp

/-- `[e, f] = h`. -/
theorem lie_raisingMatrix_loweringMatrix :
    ⁅raisingMatrix R n, loweringMatrix R n⁆ = weightMatrix R n := by
  ext i k
  have h1 : ∑ j : Fin (n + 1), (if (i : ℕ) + 1 = j then (n : R) + 1 - j else 0) *
      (if (k : ℕ) + 1 = j then (k : R) + 1 else 0) =
        if i = k then (n - i) * ((i : R) + 1) else 0 := by
    simp only [ite_mul, zero_mul]
    rw [sum_ite_val ((i : ℕ) + 1) fun j =>
      ((n : R) + 1 - j) * if (k : ℕ) + 1 = j then (k : R) + 1 else 0]
    by_cases hik : i = k
    · subst hik
      by_cases hi : (i : ℕ) + 1 < n + 1
      · simp [hi]
      · simp [show n = i by omega]
    · have : (k : ℕ) ≠ i := by omega
      simp [hik, this]
  have h2 : ∑ j : Fin (n + 1), (if (j : ℕ) + 1 = i then (j : R) + 1 else 0) *
      (if (j : ℕ) + 1 = k then (n : R) + 1 - k else 0) =
        if i = k then (i : R) * (n + 1 - i) else 0 := by
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero => simp
    | succ i =>
      simp only [add_left_inj, ite_mul, zero_mul, eq_comm (b := i)]
      rw [sum_ite_val i fun j => ((j : R) + 1) * if j + 1 = (k : ℕ) then (n : R) + 1 - k else 0,
        if_pos (by omega)]
      simp only [Fin.ext_iff]
      split_ifs with hk
      · rw [← hk]
        push_cast
        ring
      · simp
  simp only [LieRing.of_associative_ring_bracket, weightMatrix, raisingMatrix, loweringMatrix,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, h1, h2]
  split_ifs
  · ring
  · simp

variable {R} in
/-- The **irreducible representation of `sl(2)` with the highest weight `n`**, by matrices of size
`n + 1`. The standard basis of `sl(2)` acts on the basis `v₀, …, vₙ` by `h vₖ = (n - 2 k) vₖ`,
`e vₖ = (n + 1 - k) vₖ₋₁` and `f vₖ = (k + 1) vₖ₊₁`, with `v₋₁ = vₙ₊₁ = 0`. The element with the
rows `a, b` and `c, -a` is `a h + b e + c f`.

See more: kirillov-jr-lie-groups-lie-algebras p.61
See more: kirillov-jr-lie-groups-lie-algebras p.55
See more: kirillov-jr-lie-groups-lie-algebras p.62
Convention: the matrices have entries in any commutative ring, and the representation is irreducible over a field of characteristic zero; the basis consists of the monomials in a basis of the standard representation, multiplied by binomial coefficients. -/
def irreducible : sl (Fin 2) R →ₗ⁅R⁆ Matrix (Fin (n + 1)) (Fin (n + 1)) R where
  toFun A :=
    A.1 0 0 • weightMatrix R n + A.1 0 1 • raisingMatrix R n + A.1 1 0 • loweringMatrix R n
  map_add' A B := by
    have h : (A + B).1 = A.1 + B.1 := rfl
    simp only [h, Matrix.add_apply]
    module
  map_smul' c A := by
    have h : (c • A).1 = c • A.1 := rfl
    simp only [h, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    module
  map_lie' {A B} := by
    have h (C : sl (Fin 2) R) : C.1 1 1 = -C.1 0 0 := by
      have hC : Matrix.trace C.1 = 0 := C.2
      rw [Matrix.trace_fin_two] at hC
      exact eq_neg_of_add_eq_zero_right hC
    have h' : (⁅A, B⁆ : sl (Fin 2) R).1 = A.1 * B.1 - B.1 * A.1 := rfl
    have h1 := lie_weightMatrix_raisingMatrix R n
    have h2 := lie_weightMatrix_loweringMatrix R n
    have h3 := lie_raisingMatrix_loweringMatrix R n
    simp only [h', Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, h, lie_add, add_lie,
      lie_smul, smul_lie, lie_self, h1, h2, h3, ← lie_skew (raisingMatrix R n) (weightMatrix R n),
      ← lie_skew (loweringMatrix R n)]
    module

end Published2.SlTwo
