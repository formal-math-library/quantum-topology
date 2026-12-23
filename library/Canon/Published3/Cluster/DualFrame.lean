/-
The dual of a decorated flag, on frames.
-/
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Dual decorated flags

A decorated flag of a vector space of dimension `m` with a volume form consists of the members of a
complete flag and a volume in each of them. The annihilators of the members, with the complementary
volumes, form a decorated flag of the dual space. For the space `K ^ m` both are given by frames,
the columns of invertible matrices.

## Main definition

* `Published3.dualFrame g`: a frame of the dual of the decorated flag with the frame `g`.
-/

namespace Published3

open Matrix
open scoped MatrixGroups

/-- The frame of the **dual decorated flag**.  From the columns `e₁, …, eₘ` of `g` it passes to the
vectors `eᵐ, -eᵐ⁻¹, eᵐ⁻², …` of the dual basis, the rows of `g⁻¹`, in the opposite order and with
alternating signs; the product of the first `k` of them is `eᵐ⁻ᵏ⁺¹ ∧ ⋯ ∧ eᵐ`.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.82
Convention: the dual space of K ^ m is K ^ m by the standard pairing; the frames of decorated flags have determinant 1, and the formula is used for all invertible matrices. -/
def dualFrame {K : Type*} [Field K] {m : ℕ} (g : GL (Fin m) K) : GL (Fin m) K where
  val := Matrix.of fun i j => (-1) ^ (j : ℕ) * g⁻¹.val j.rev i
  inv := Matrix.of fun i j => (-1) ^ (i : ℕ) * g.val j i.rev
  val_inv := by
    ext i j
    have h : ∑ k, g.val j k * g⁻¹.val k i = (1 : Matrix (Fin m) (Fin m) K) j i := by
      rw [← Matrix.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [Matrix.mul_apply, ← Matrix.transpose_one, Matrix.transpose_apply, ← h,
      ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [of_apply, Fin.revPerm_apply, Fin.rev_rev]
    rw [mul_mul_mul_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, mul_comm]
  inv_val := by
    ext i j
    have h : ∑ k, g⁻¹.val j.rev k * g.val k i.rev = (1 : Matrix (Fin m) (Fin m) K) j.rev i.rev := by
      rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h' : ∑ k, (-1) ^ (i : ℕ) * g.val k i.rev * ((-1) ^ (j : ℕ) * g⁻¹.val j.rev k) =
        (-1) ^ (i : ℕ) * (-1) ^ (j : ℕ) * ∑ k, g⁻¹.val j.rev k * g.val k i.rev := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_mul_mul_comm, mul_comm (g.val k i.rev)]
    rw [Matrix.mul_apply]
    simp only [of_apply]
    rw [h', h, Matrix.one_apply, Matrix.one_apply]
    obtain rfl | hij := eq_or_ne i j
    · simp [← mul_pow]
    · simp [hij, hij.symm]

end Published3
