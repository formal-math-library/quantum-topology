/-
Systems of matrix units in a star-algebra.
-/
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Matrix units

A system of `n × n` matrix units in a star-algebra `A` is a copy of the matrices with a single entry
`1`.  An algebra with such a system consists of the matrices over the commutant of the system.

## Main definitions

* `Published2.IsMatrixUnits e`: the elements `e i j` form a system of matrix units.
* `Published2.IsMatrixUnits.matrixEquiv`: the isomorphism of `A` with the matrices over the
  commutant.
-/

namespace Published2

variable {ι A : Type*} [Fintype ι]

/-- The elements `e i j` of the star-ring `A` form a **system of matrix units**: they multiply like
the matrices with a single entry `1`, that is `e i j * e j k = e i k` and `e i j * e k l = 0` for
`j ≠ k`, the sum of the `e i i` is the unit, and the adjoint of `e i j` is `e j i`.

See more: standard textbooks
Convention: the system is self-adjoint and its unit is that of `A`. -/
structure IsMatrixUnits [Semiring A] [StarRing A] (e : ι → ι → A) : Prop where
  /-- The product of two units that fit together. -/
  mul_eq : ∀ i j k, e i j * e j k = e i k
  /-- The product of two units that do not fit together. -/
  mul_eq_zero : ∀ i j k l, j ≠ k → e i j * e k l = 0
  /-- The diagonal units add up to the unit. -/
  sum_eq_one : ∑ i, e i i = 1
  /-- The adjoint of a unit. -/
  star_eq : ∀ i j, star (e i j) = e j i

namespace IsMatrixUnits

variable {R : Type*} [CommSemiring R] [StarRing R] [Ring A] [StarRing A] [Algebra R A]
  [StarModule R A] {e : ι → ι → A}

open StarSubalgebra

private theorem entry_mul (h : IsMatrixUnits e) (a : A) (i j p q : ι) :
    (∑ k, e k i * a * e j k) * e p q = e p i * a * e j q := by
  rw [Finset.sum_mul, Finset.sum_eq_single p]
  · rw [mul_assoc _ (e j p), h.mul_eq]
  · intro k _ hk
    rw [mul_assoc, h.mul_eq_zero _ _ _ _ hk, mul_zero]
  · exact fun hp => absurd (Finset.mem_univ _) hp

private theorem mul_entry (h : IsMatrixUnits e) (a : A) (i j p q : ι) :
    e p q * ∑ k, e k i * a * e j k = e p i * a * e j q := by
  rw [Finset.mul_sum, Finset.sum_eq_single q]
  · rw [← mul_assoc, ← mul_assoc, h.mul_eq]
  · intro k _ hk
    rw [← mul_assoc, ← mul_assoc, h.mul_eq_zero _ _ _ _ hk.symm, zero_mul, zero_mul]
  · exact fun hq => absurd (Finset.mem_univ _) hq

private theorem entry_mem (h : IsMatrixUnits e) (a : A) (i j : ι) :
    ∑ k, e k i * a * e j k ∈ centralizer R (Set.range fun p : ι × ι => e p.1 p.2) := by
  rw [mem_centralizer_iff]
  rintro _ ⟨⟨p, q⟩, rfl⟩
  exact ⟨by rw [h.mul_entry, h.entry_mul], by rw [h.star_eq, h.mul_entry, h.entry_mul]⟩

/-- **The decomposition by matrix units**: a star-algebra `A` with a system of matrix units `e` is
isomorphic to the algebra of matrices over the commutant of the system.  The element `a` has the
entries `∑ k, e k i * a * e j k`, and the matrix with entries `c i j` in the commutant comes from
`∑ i, ∑ j, c i j * e i j`.

See more: standard textbooks -/
def matrixEquiv (R : Type*) [CommSemiring R] [StarRing R] [Algebra R A] [StarModule R A]
    (h : IsMatrixUnits e) :
    A ≃⋆ₐ[R] Matrix ι ι (centralizer R (Set.range fun p : ι × ι => e p.1 p.2)) where
  toFun a := Matrix.of fun i j => ⟨∑ k, e k i * a * e j k, h.entry_mem a i j⟩
  invFun c := ∑ i, ∑ j, (c i j : A) * e i j
  left_inv a := by
    simp_rw [Matrix.of_apply, h.entry_mul, ← Finset.mul_sum, h.sum_eq_one, mul_one,
      ← Finset.sum_mul, h.sum_eq_one, one_mul]
  right_inv c := by
    ext i j
    have hc : ∀ p q k l, e k l * (c p q : A) = c p q * e k l := fun p q k l =>
      ((mem_centralizer_iff R).1 (c p q).2 _ ⟨(k, l), rfl⟩).1
    show ∑ k, e k i * (∑ p, ∑ q, (c p q : A) * e p q) * e j k = c i j
    have hk : ∀ k, e k i * (∑ p, ∑ q, (c p q : A) * e p q) * e j k = c i j * e k k := fun k => by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i]
      · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j]
        · rw [← mul_assoc, hc, mul_assoc, mul_assoc, ← mul_assoc (e k i), h.mul_eq, h.mul_eq]
        · intro q _ hq
          rw [← mul_assoc, mul_assoc, h.mul_eq_zero _ _ _ _ hq, mul_zero]
        · exact fun hq => absurd (Finset.mem_univ _) hq
      · intro p _ hp
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [← mul_assoc, hc, mul_assoc (c p q : A), h.mul_eq_zero _ _ _ _ hp.symm, mul_zero,
          zero_mul]
      · exact fun hp => absurd (Finset.mem_univ _) hp
    simp_rw [hk, ← Finset.mul_sum, h.sum_eq_one, mul_one]
  map_add' a b := by
    ext i j
    simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_mul' a b := by
    ext i j
    rw [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum]
    simp_rw [Matrix.of_apply, MulMemClass.coe_mul]
    have hl : ∀ l, (∑ k, e k i * a * e l k) * ∑ k, e k l * b * e j k =
        ∑ k, e k i * a * e l l * (b * e j k) := fun l => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc (e k l), ← mul_assoc, h.entry_mul]
    simp_rw [hl]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, h.sum_eq_one, mul_one, mul_assoc]
  map_star' a := by
    ext i j
    show ∑ k, e k i * star a * e j k = star (∑ k, e k j * a * e i k)
    simp [star_sum, h.star_eq, mul_assoc]
  map_smul' r a := by
    ext i j
    simp [Finset.smul_sum]

end IsMatrixUnits

end Published2
