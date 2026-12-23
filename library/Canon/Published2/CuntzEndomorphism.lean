import Canon.Lemmas.Links2.CuntzEndomorphism.Basic
import Mathlib.Algebra.Star.StarAlgHom

/-!
# The canonical endomorphism of a Cuntz family

A Cuntz family `v` in a star algebra, such as the generators of the Cuntz algebra, gives the
endomorphism `x ↦ ∑ i, v i * x * star (v i)`. It is the shift on the tensor products of matrix
algebras inside the Cuntz algebra.

## Main definition

* `Published2.IsCuntzFamily.endomorphism`
-/

namespace Published2.IsCuntzFamily

/-- The **canonical endomorphism** `x ↦ ∑ i, v i * x * star (v i)` of a star algebra `A` with a
Cuntz family `v`.

See more: standard notion (Conti, Hong and Szymański, Endomorphisms of the Cuntz algebras, arXiv:1102.4875,
Section 2 (after Doplicher and Roberts, 1989); Izumi, The classification of 3^n subfactors and
related fusion categories, arXiv:1609.07604, 2.4)
Convention: for a Cuntz family in any star algebra over a commutative ring; for the generators of a Cuntz algebra it is Cuntz's endomorphism. -/
def endomorphism (R : Type*) {ι A : Type*} [CommSemiring R] [Fintype ι] [Semiring A] [StarRing A]
    [Algebra R A] {v : ι → A} (hv : IsCuntzFamily v) : A →⋆ₐ[R] A where
  toFun x := ∑ i, v i * x * star (v i)
  map_one' := by simp only [mul_one, hv.sum_mul_star]
  map_mul' := hv.sum_conj_mul
  map_zero' := by simp
  map_add' x y := by simp only [mul_add, add_mul, Finset.sum_add_distrib]
  commutes' r := by
    simp only [← Algebra.commutes r, mul_assoc, ← Finset.mul_sum, hv.sum_mul_star, mul_one]
  map_star' := sum_conj_star

end Published2.IsCuntzFamily
