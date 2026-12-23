import Canon.RepresentationTheory.QuantumGroup.HabiroLe.QPochhammer
import Canon.Algebra.BigOperators.QPochhammerSymbol
import Canon.NumberTheory.HabiroRing.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the `q`-Pochhammer symbol in an algebra over `ℤ[q]`

The symbol is computed for small `n`, in the integers with `q = 3`, in `ℤ[q]` itself and in a
ring of matrices, which is not commutative. Its two recursions, its independence of the order of
the factors and its compatibility with homomorphisms of algebras are proved, and it is compared
with the symbols of a commutative ring and with `(q)_n`.
-/

namespace Algebra.QPochhammerSanity

open Polynomial

section Ring

variable {R : Type*} [Ring R] [Algebra ℤ[X] R]

/-- `(x; q)_0 = 1`: the empty product. -/
theorem qPochhammer_zero (x : R) : Algebra.qPochhammer x 0 = 1 := by
  simp [Algebra.qPochhammer]

/-- `(x; q)_1 = 1 - x`: the product starts with the power `q ^ 0`. -/
theorem qPochhammer_one (x : R) : Algebra.qPochhammer x 1 = 1 - x := by
  simp [Algebra.qPochhammer]

/-- `(x; q)_{n + 1} = (x; q)_n (1 - x q ^ n)`. -/
theorem qPochhammer_succ (x : R) (n : ℕ) :
    Algebra.qPochhammer x (n + 1) =
      Algebra.qPochhammer x n * (1 - x * algebraMap ℤ[X] R (X ^ n)) := by
  simp [Algebra.qPochhammer, List.range_succ]

/-- `(x; q)_2 = (1 - x) (1 - x q)`. -/
theorem qPochhammer_two (x : R) :
    Algebra.qPochhammer x 2 = (1 - x) * (1 - x * algebraMap ℤ[X] R X) := by
  rw [qPochhammer_succ, qPochhammer_one, pow_one]

/-- `(x; q)_3 = (1 - x) (1 - x q) (1 - x q ^ 2)`. -/
theorem qPochhammer_three (x : R) :
    Algebra.qPochhammer x 3 =
      (1 - x) * (1 - x * algebraMap ℤ[X] R X) * (1 - x * algebraMap ℤ[X] R (X ^ 2)) := by
  rw [qPochhammer_succ, qPochhammer_two]

/-- Any two factors of the symbol commute, although `R` need not be commutative. -/
theorem commute_factor (x : R) (i j : ℕ) :
    Commute (1 - x * algebraMap ℤ[X] R (X ^ i)) (1 - x * algebraMap ℤ[X] R (X ^ j)) := by
  have h : Commute (x * algebraMap ℤ[X] R (X ^ i)) (x * algebraMap ℤ[X] R (X ^ j)) :=
    ((Commute.refl x).mul_right (Algebra.commute_algebraMap_right _ x)).mul_left
      (Algebra.commute_algebraMap_left _ _)
  exact (Commute.one_right _).sub_right ((Commute.one_left _).sub_left h)

/-- The symbol does not depend on the order of its factors: multiplying the factors
`1 - x q ^ j` along any enumeration of `0, …, n - 1` gives `(x; q)_n`. -/
theorem prod_eq_qPochhammer_of_perm (x : R) {n : ℕ} {l : List ℕ} (h : l.Perm (List.range n)) :
    (l.map fun j => 1 - x * algebraMap ℤ[X] R (X ^ j)).prod = Algebra.qPochhammer x n :=
  (h.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun i j => commute_factor x i j))

/-- `(x; q)_{n + 1} = (1 - x) (x q; q)_n`: the recursion that splits off the first factor. -/
theorem qPochhammer_succ' (x : R) (n : ℕ) :
    Algebra.qPochhammer x (n + 1) =
      (1 - x) * Algebra.qPochhammer (x * algebraMap ℤ[X] R X) n := by
  induction n with
  | zero => simp [qPochhammer_one, qPochhammer_zero]
  | succ n ih =>
    rw [qPochhammer_succ, ih, qPochhammer_succ, mul_assoc, mul_assoc x, ← map_mul, ← pow_succ']

/-- `(0; q)_n = 1`. -/
theorem qPochhammer_zero_left (n : ℕ) : Algebra.qPochhammer (0 : R) n = 1 := by
  induction n with
  | zero => exact qPochhammer_zero 0
  | succ n ih => rw [qPochhammer_succ, ih]; simp

/-- `(1; q)_n = 0` for `n ≥ 1`: the first factor is `1 - 1`. -/
theorem qPochhammer_one_left_succ (n : ℕ) : Algebra.qPochhammer (1 : R) (n + 1) = 0 := by
  rw [qPochhammer_succ']; simp

/-- A homomorphism of algebras over `ℤ[q]` carries `(x; q)_n` to `(f x; q)_n`. -/
theorem map_qPochhammer {S : Type*} [Ring S] [Algebra ℤ[X] S] (f : R →ₐ[ℤ[X]] S) (x : R)
    (n : ℕ) : f (Algebra.qPochhammer x n) = Algebra.qPochhammer (f x) n := by
  induction n with
  | zero => simp [qPochhammer_zero]
  | succ n ih => simp [qPochhammer_succ, ih]

/-- The symbol of an algebra over `ℤ[q]` is the symbol of an algebra over a commutative ring,
taken at the variable `q` of `ℤ[q]`. -/
theorem qPochhammer_eq_qPochhammerSymbol_X (x : R) (n : ℕ) :
    Algebra.qPochhammer x n = qPochhammerSymbol x (X : ℤ[X]) n := by
  unfold Algebra.qPochhammer qPochhammerSymbol
  congr 2
  funext j
  rw [Algebra.smul_def, Algebra.commutes]

end Ring

section CommRing

variable {R : Type*} [CommRing R] [Algebra ℤ[X] R]

/-- In a commutative algebra the symbol is the product over `j < n` of `1 - x q ^ j`. -/
theorem qPochhammer_eq_prod (x : R) (n : ℕ) :
    Algebra.qPochhammer x n = ∏ j ∈ Finset.range n, (1 - x * algebraMap ℤ[X] R (X ^ j)) := by
  induction n with
  | zero => simp [qPochhammer_zero]
  | succ n ih => rw [qPochhammer_succ, ih, Finset.prod_range_succ]

/-- In a commutative algebra over `ℤ[q]` the symbol is `(x; q)_n` taken at the image of `q`. -/
theorem qPochhammer_eq_qPochhammerSymbol (x : R) (n : ℕ) :
    Algebra.qPochhammer x n = qPochhammerSymbol x (algebraMap ℤ[X] R X) n := by
  unfold Algebra.qPochhammer qPochhammerSymbol
  congr 2
  funext j
  rw [smul_eq_mul, map_pow, mul_comm]

end CommRing

/-- In `ℤ[q]` itself, `(q; q)_n = (1 - q) (1 - q ^ 2) ⋯ (1 - q ^ n)` is the symbol `(q)_n`. -/
theorem qPochhammer_X (n : ℕ) :
    Algebra.qPochhammer (X : ℤ[X]) n = Polynomial.qPochhammer ℤ n := by
  simp [qPochhammer_eq_prod, Polynomial.qPochhammer, pow_succ']

/-- In `ℤ[q]`, `(1; q)_1 = 0` is not `1 - q`: the product does not start with the power `q`. -/
theorem qPochhammer_one_one_ne : Algebra.qPochhammer (1 : ℤ[X]) 1 ≠ 1 - X := by
  rw [qPochhammer_one, sub_self]
  intro h
  simpa using congrArg (eval 0) h

/-- `(2; 3)_2 = (1 - 2) (1 - 2 · 3) = 5` in the integers, an algebra over `ℤ[q]` through the
evaluation at `q = 3`. -/
theorem qPochhammer_two_three :
    @Algebra.qPochhammer ℤ _ (evalRingHom (3 : ℤ)).toAlgebra 2 2 = 5 := by
  let _ : Algebra ℤ[X] ℤ := (evalRingHom (3 : ℤ)).toAlgebra
  rw [qPochhammer_two]
  simp [RingHom.algebraMap_toAlgebra]

/-- In the matrices of size two over `ℤ[q]`, which do not commute, the symbol `(x; q)_2` of the
nilpotent matrix `x` with a single entry `1` is `1 - (1 + q) x`. -/
theorem qPochhammer_matrix :
    Algebra.qPochhammer (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ[X]) 2 =
      !![1, -(1 + X); 0, 1] := by
  rw [qPochhammer_two, Algebra.algebraMap_eq_smul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply]

/-- `(x; q)_0 = 1` for the symbol of an algebra over a commutative ring. -/
theorem qPochhammerSymbol_zero {R B : Type*} [CommRing R] [Ring B] [Algebra R B] (x : B)
    (q : R) : qPochhammerSymbol x q 0 = 1 := by
  simp [qPochhammerSymbol]

/-- `(x; q)_1 = 1 - x` for the symbol of an algebra over a commutative ring. -/
theorem qPochhammerSymbol_one {R B : Type*} [CommRing R] [Ring B] [Algebra R B] (x : B)
    (q : R) : qPochhammerSymbol x q 1 = 1 - x := by
  simp [qPochhammerSymbol]

/-- `(x; q)_{n + 1} = (x; q)_n (1 - q ^ n x)`. -/
theorem qPochhammerSymbol_succ {R B : Type*} [CommRing R] [Ring B] [Algebra R B] (x : B)
    (q : R) (n : ℕ) :
    qPochhammerSymbol x q (n + 1) = qPochhammerSymbol x q n * (1 - q ^ n • x) := by
  simp [qPochhammerSymbol, List.range_succ]

/-- `(2; 3)_2 = (1 - 2) (1 - 3 · 2) = 5` in the integers. -/
theorem qPochhammerSymbol_two_three : qPochhammerSymbol (2 : ℤ) (3 : ℤ) 2 = 5 := by
  decide

/-- At `q = 1` the symbol is a power: `(x; 1)_n = (1 - x) ^ n`. -/
theorem qPochhammerSymbol_one_right {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (x : B) (n : ℕ) : qPochhammerSymbol x (1 : R) n = (1 - x) ^ n := by
  induction n with
  | zero => simp [qPochhammerSymbol_zero]
  | succ n ih => rw [qPochhammerSymbol_succ, ih, one_pow, one_smul, pow_succ]

/-- On a commutative ring, as an algebra over itself, the symbol is the product over `j < n` of
`1 - x q ^ j`. -/
theorem qPochhammerSymbol_self {R : Type*} [CommRing R] (x q : R) (n : ℕ) :
    qPochhammerSymbol x q n = ∏ j ∈ Finset.range n, (1 - x * q ^ j) := by
  induction n with
  | zero => simp [qPochhammerSymbol_zero]
  | succ n ih =>
    rw [qPochhammerSymbol_succ, ih, Finset.prod_range_succ, smul_eq_mul, mul_comm x]

/-- On a commutative ring the symbol is `Ring.qPochhammer`, the symbol of two elements of a
commutative ring. -/
theorem qPochhammerSymbol_eq_ring_qPochhammer {R : Type*} [CommRing R] (x q : R) (n : ℕ) :
    qPochhammerSymbol x q n = Ring.qPochhammer x q n :=
  qPochhammerSymbol_self x q n

/-- In the matrices of size two over `ℤ`, with `q = 2`, the symbol `(x; q)_2` of the nilpotent
matrix `x` with a single entry `1` is `1 - 3 x`. -/
theorem qPochhammerSymbol_matrix :
    qPochhammerSymbol (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) (2 : ℤ) 2 =
      !![1, -3; 0, 1] := by
  decide

end Algebra.QPochhammerSanity
