/-
Tests for the formal codegrees of based rings.
-/
import Canon.Lemmas.Links3.BasedRing.Character
import Canon.Lemmas.Links3.BasedRing.GroupRing
import Canon.Lemmas.PerronFrobenius.ZPlusRing
import Canon.Published3.BasedRing.FormalCodegree

/-!
# Tests for the formal codegrees of based rings

Over the complex numbers the formal codegree of a character is the sum of the squares of the
absolute values of the character at the basis elements. For the Frobenius–Perron dimension it is the
dimension of the ring, and for a group ring it is the order of the group.
-/

namespace Published3

namespace FormalCodegreeSanity

open BasedRingCharacter

variable {ι A : Type*} [Fintype ι] [Ring A]

/-- Link. Over the complex numbers the formal codegree is the sum of the squares of the absolute
values of the dimensions. -/
theorem formalCodegree_complex (R : BasedRing ι A) (χ : A →+* ℂ) :
    formalCodegree R χ = ((∑ i, ‖χ (R.basis i)‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [map_dual, Complex.mul_conj']

/-- Link. For the character with positive values on the basis, the Frobenius–Perron dimension, the
formal codegree is the Frobenius–Perron dimension of the ring. -/
theorem formalCodegree_of_pos (R : BasedRing ι A) (χ : A →+* ℝ) (hχ : ∀ i, 0 < χ (R.basis i)) :
    formalCodegree R χ = ZPlusRingB.FPdimRing R.basis := by
  rw [ZPlusRingB.FPdimRing, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_dual_real, ZPlusRingB.FPdim_eq_of_ringHom_pos R.basis R.isZPlusBasis χ hχ, sq]

/-- Value. Every character of the group ring of a finite group has the order of the group as its
formal codegree. -/
theorem formalCodegree_groupRing {G K : Type*} [Group G] [Fintype G] [CommRing K]
    (χ : MonoidAlgebra ℤ G →+* K) : formalCodegree (BasedRing.groupRing G) χ = Fintype.card G := by
  have h (g : G) : χ ((BasedRing.groupRing G).basis g) * χ ((BasedRing.groupRing G).basis g⁻¹) =
      1 := by
    rw [← map_mul, BasedRing.groupRing_basis, BasedRing.groupRing_basis, ← map_mul, mul_inv_cancel,
      map_one, map_one]
  exact (Finset.sum_congr rfl fun g _ => h g).trans (by simp)

/-- Value. A character of order three of the group ring of the group of order three has the formal
codegree `3`. -/
theorem formalCodegree_orderThree :
    formalCodegree (BasedRing.groupRing (Multiplicative (ZMod 3))) BasedRing.orderThree = 3 := by
  rw [formalCodegree_groupRing]
  rfl

end FormalCodegreeSanity

end Published3
