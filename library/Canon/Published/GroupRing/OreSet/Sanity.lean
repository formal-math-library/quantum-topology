/-
Tests for the Ore set of the group algebra of an amenable group.
-/
import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Lemmas.Links2.InvariantMean.Groups
import Canon.Lemmas.RingTheory.OreDomain
import Canon.Lemmas.RingTheory.OreFractionField
import Canon.Published.GroupRing.OreSet
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Opposite

/-!
# Tests for the Ore set of the group algebra of an amenable group

* The group algebra is an Ore domain on both sides and has a skew field of fractions, as over the
  group of integers.
* The group ring of the free group on two generators has no common left multiples.
-/

namespace Published.GroupRing.OreSetSanity

open Published2
open scoped MonoidAlgebra nonZeroDivisors

universe u v

variable {R : Type u} {G : Type v} [CommRing R] [Group G]

/-- The group algebra of a group over a commutative ring is its own opposite. -/
noncomputable def opEquiv (R G : Type*) [CommRing R] [Group G] : R[G] ≃+* R[G]ᵐᵒᵖ :=
  ((MonoidAlgebra.mapRingEquiv G (RingEquiv.toOpposite R)).trans
    (MonoidAlgebra.mapDomainRingEquiv _ (MulEquiv.inv' G))).trans MonoidAlgebra.opRingEquiv.symm

/-- The group algebra is an Ore domain, with common left multiples. -/
theorem isOreDomain_op (hG : IsAmenable G) [NoZeroDivisors R[G]] [Nontrivial R] :
    IsOreDomain R[G]ᵐᵒᵖ :=
  isOreDomain_op_iff_nonempty_oreSet.2 ⟨NoZeroDivisors.to_isDomain _, ⟨oreSet hG⟩⟩

/-- The group algebra is an Ore domain, with common right multiples. -/
theorem isOreDomain (hG : IsAmenable G) [NoZeroDivisors R[G]] [Nontrivial R] :
    IsOreDomain R[G] := by
  refine ⟨NoZeroDivisors.to_isDomain _, fun a b ha hb => ?_⟩
  obtain ⟨c, d, h1, h2⟩ := (isOreDomain_op hG).2 (opEquiv R G a) (opEquiv R G b)
    ((map_ne_zero_iff _ (opEquiv R G).injective).2 ha)
    ((map_ne_zero_iff _ (opEquiv R G).injective).2 hb)
  refine ⟨(opEquiv R G).symm c, (opEquiv R G).symm d, ?_, fun h0 => h2 ?_⟩
  · simpa using congrArg (opEquiv R G).symm h1
  · simpa using congrArg (opEquiv R G) h0

/-- The Ore localization is the skew field of fractions of the group algebra. -/
theorem isSkewFieldOfFractions (hG : IsAmenable G) [NoZeroDivisors R[G]] [Nontrivial R] :
    IsSkewFieldOfFractions (toOreField (R := R) hG) := by
  let _ := oreSet (R := R) hG
  have h (a b : R[G]) (ha : a ≠ 0) (hb : b ≠ 0) : ∃ c d, c ≠ 0 ∧ d ≠ 0 ∧ a * c = b * d := by
    obtain ⟨c, d, h1, h2⟩ := (isOreDomain hG).2 a b ha hb
    exact ⟨c, d, right_ne_zero_of_mul h2, right_ne_zero_of_mul (h1 ▸ h2), h1⟩
  exact ⟨OreLocalization.numeratorHom_injective, OreLocalization.exists_eq_mul_inv h⟩

/-- Over the group of integers `x - 1` is invertible in the Ore localization. -/
theorem isUnit_sub_one :
    IsUnit (toOreField (R := ℤ) (isAmenable_of_commGroup (A := Multiplicative ℤ))
      (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd 1) - 1)) := by
  let _ := oreSet (R := ℤ) (isAmenable_of_commGroup (A := Multiplicative ℤ))
  refine (OreLocalization.numeratorHom_ne_zero (T := ℤ[Multiplicative ℤ]) fun h => ?_).isUnit
  have h1 := congrArg (fun a => a.coeff 1) h
  simp [MonoidAlgebra.one_def] at h1

/-- Left multiples of `x - 1` and `y - 1` are different in the group ring of the free group on `x`
and `y`, unless they are zero. -/
theorem eq_zero_of_mul_eq_mul {u v : ℤ[FreeGroup Bool]}
    (h : u * (MonoidAlgebra.of ℤ _ (FreeGroup.of true) - 1) =
      v * (MonoidAlgebra.of ℤ _ (FreeGroup.of false) - 1)) : u = 0 := by
  have h' := congrArg (FreeGroup.foxDerivativeB true) h
  rw [FreeGroup.foxDerivative_mul, FreeGroup.foxDerivative_mul, map_sub, map_sub,
    FreeGroup.foxDerivative_of_of, FreeGroup.foxDerivative_of_of, FreeGroup.foxDerivative_one,
    FreeGroup.sum_coeff_sub, FreeGroup.sum_coeff_sub, FreeGroup.sum_coeff_of,
    FreeGroup.sum_coeff_of, FreeGroup.sum_coeff_one] at h'
  simpa using h'

/-- The group ring of the free group on two generators has no common left multiples. -/
theorem not_isOreDomain_freeGroup : ¬ IsOreDomain ℤ[FreeGroup Bool]ᵐᵒᵖ := by
  have hne (b : Bool) : MonoidAlgebra.of ℤ _ (FreeGroup.of b) - 1 ≠ 0 := fun h => by
    have h' := congrArg (FreeGroup.foxDerivativeB b) h
    rw [map_sub, FreeGroup.foxDerivative_of_of, FreeGroup.foxDerivative_one] at h'
    simp at h'
  intro h
  obtain ⟨c, d, h1, h2⟩ := rightOreCondition_op_iff.1 h.2 _ _ (hne true) (hne false)
  exact h2 (by rw [eq_zero_of_mul_eq_mul h1, zero_mul])

end Published.GroupRing.OreSetSanity
