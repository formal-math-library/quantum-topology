/-
Tests for `IsOreDomain`.
-/
import Canon.RingTheory.OreDomain
import Canon.Lemmas.RingTheory.OreDomain
import Canon.Lemmas.RingTheory.OreCondition
import Canon.Lemmas.RingTheory.SkewPolynomialOre
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.ZMod.Basic

/-!
# Tests for Ore domains

Examples: commutative domains, division rings, the Lipschitz quaternions `ℍ[ℤ]` (noncommutative,
not a division ring). Non-examples: the free algebra on two generators (a domain without common
multiples), `ZMod 4` (common multiples, but not a domain), and the skew polynomial ring
`𝔽₂(T)[X; Frobenius]`, a domain with common left multiples but without common right multiples:
its opposite is an Ore domain and it is not, so that the side matters. Properties: right
Noetherian domains are Ore, the link with Mathlib's Ore sets, the unfolding for the opposite
ring, and the embedding into a division ring.
-/

namespace OreDomainSanity

open scoped Quaternion nonZeroDivisors

universe u

/-! ### Examples -/

/-- The integers are an Ore domain. -/
theorem isOreDomain_int : IsOreDomain ℤ :=
  IsOreDomain.of_commRing ℤ

/-- Every commutative domain is an Ore domain. -/
theorem isOreDomain_of_commRing (S : Type*) [CommRing S] [IsDomain S] : IsOreDomain S :=
  IsOreDomain.of_commRing S

/-- Every division ring is an Ore domain. -/
theorem isOreDomain_of_divisionRing (D : Type*) [DivisionRing D] : IsOreDomain D :=
  IsOreDomain.of_divisionRing D

/-- Hamilton's quaternions are an Ore domain. -/
theorem isOreDomain_quaternion_real : IsOreDomain ℍ[ℝ] :=
  IsOreDomain.of_divisionRing _

/-- The Lipschitz quaternions `ℍ[ℤ]` are an Ore domain: `a * (star a * b) = b * (a * star a)`
is a common right multiple. -/
theorem isOreDomain_quaternion_int : IsOreDomain ℍ[ℤ] :=
  ⟨inferInstance, fun a b ha hb => ⟨star a * b, a * star a,
    Quaternion.mul_star_mul_eq_mul_mul_star a b,
    mul_ne_zero ha (mul_ne_zero (star_ne_zero.mpr ha) hb)⟩⟩

/-- The opposite ring of the Lipschitz quaternions is an Ore domain as well:
`(b * star a) * a = (star a * a) * b` is a common left multiple. -/
theorem isOreDomain_quaternion_int_op : IsOreDomain (ℍ[ℤ])ᵐᵒᵖ :=
  isOreDomain_op_iff.mpr ⟨inferInstance, fun a b ha hb => ⟨b * star a, star a * a,
    Quaternion.star_mul_mul_eq_mul_star_mul a b,
    mul_ne_zero (mul_ne_zero hb (star_ne_zero.mpr ha)) ha⟩⟩

/-- The Lipschitz quaternions are not commutative: `i * j ≠ j * i`. -/
theorem quaternion_int_not_commutative :
    (⟨0, 1, 0, 0⟩ : ℍ[ℤ]) * ⟨0, 0, 1, 0⟩ ≠ ⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩ := by
  intro h
  have := congrArg QuaternionAlgebra.imK h
  norm_num at this

/-- The Lipschitz quaternions are not a division ring: `2` has no inverse. -/
theorem quaternion_int_two_not_isUnit : ¬ IsUnit (2 : ℍ[ℤ]) := by
  rintro ⟨u, hu⟩
  have h1 : (2 : ℍ[ℤ]) * (u⁻¹ : (ℍ[ℤ])ˣ) = 1 := by rw [← hu]; exact u.mul_inv
  have h2 := congrArg Quaternion.normSq h1
  rw [map_mul, map_one] at h2
  have h3 : Quaternion.normSq (2 : ℍ[ℤ]) = 4 := by
    have := Quaternion.normSq_natCast (R := ℤ) 2
    norm_num at this
    exact this
  rw [h3] at h2
  have h4 : (4 : ℤ) ∣ 1 := Dvd.intro _ h2
  omega

/-! ### Non-examples -/

/-- The free algebra on two generators does not satisfy the right Ore condition: its two
generators have no nonzero common right multiple. -/
theorem not_rightOreCondition_freeAlgebra : ¬ RightOreCondition (FreeAlgebra ℚ (Fin 2)) :=
  _root_.not_rightOreCondition_freeAlgebra

/-- The free algebra on two generators is a domain, but not an Ore domain. -/
theorem not_isOreDomain_freeAlgebra : ¬ IsOreDomain (FreeAlgebra ℚ (Fin 2)) :=
  fun h => not_rightOreCondition_freeAlgebra h.2

/-- In the free algebra on two generators, the generators have no nonzero common left
multiple either. -/
theorem not_rightOreCondition_freeAlgebra_op :
    ¬ RightOreCondition (FreeAlgebra ℚ (Fin 2))ᵐᵒᵖ :=
  _root_.not_rightOreCondition_freeAlgebra_op

/-- The opposite of the free algebra on two generators is not an Ore domain either. -/
theorem not_isOreDomain_freeAlgebra_op : ¬ IsOreDomain (FreeAlgebra ℚ (Fin 2))ᵐᵒᵖ :=
  fun h => not_rightOreCondition_freeAlgebra_op h.2

/-- `ZMod 4` has nonzero common multiples of nonzero elements. -/
theorem rightOreCondition_zmod_four : RightOreCondition (ZMod 4) := by
  unfold RightOreCondition
  decide

/-- `ZMod 4` is not an Ore domain, because it is not a domain. -/
theorem not_isOreDomain_zmod_four : ¬ IsOreDomain (ZMod 4) := by
  intro h
  have hd : IsDomain (ZMod 4) := h.1
  have : (2 : ZMod 4) * 2 = 0 := by decide
  rcases mul_eq_zero.mp this with h2 | h2 <;> exact absurd h2 (by decide)

/-! ### One side only

The ring of skew polynomials over `𝔽₂(T)` with `X * a = a ^ 2 * X` is a domain in which nonzero
elements have nonzero common left multiples, but `X` and `T X` have no nonzero common right
multiple. -/

section SkewPolynomial

/-- Over a field `K` with an endomorphism `σ` (the action of `Multiplicative ℕ` in which
`ofAdd 1` acts as `σ`) that misses some element `t`, the skew polynomial ring `K[X; σ]`, with
`X * a = σ a * X`, is a domain whose opposite ring is an Ore domain, but it is not an Ore
domain: `X` and `t X` have no nonzero common right multiple. -/
theorem not_isOreDomain_skewPolynomial (K : Type*) [Field K]
    [MulSemiringAction (Multiplicative ℕ) K] (t : K)
    (ht : ∀ a : K, Multiplicative.ofAdd 1 • a ≠ t) :
    IsDomain (SkewPolynomial K) ∧ IsOreDomain (SkewPolynomial K)ᵐᵒᵖ ∧
      ¬ IsOreDomain (SkewPolynomial K) :=
  _root_.not_isOreDomain_skewPolynomial K t ht

/-- The skew polynomial ring `𝔽₂(T)[X; Frobenius]`, with `X * a = a ^ 2 * X`, is a domain whose
opposite ring is an Ore domain, but it is not an Ore domain: common left multiples do not give
common right multiples. -/
theorem exists_isOreDomain_op_not_isOreDomain_skewPolynomial :
    ∃ _ : MulSemiringAction (Multiplicative ℕ) (RatFunc (ZMod 2)),
      (∀ a : RatFunc (ZMod 2), Multiplicative.ofAdd 1 • a = a ^ 2) ∧
      IsDomain (SkewPolynomial (RatFunc (ZMod 2))) ∧
      IsOreDomain (SkewPolynomial (RatFunc (ZMod 2)))ᵐᵒᵖ ∧
      ¬ IsOreDomain (SkewPolynomial (RatFunc (ZMod 2))) :=
  _root_.exists_isOreDomain_op_not_isOreDomain_skewPolynomial

end SkewPolynomial

/-! ### Properties -/

/-- **Goodearl–Warfield, Corollary 6.7**: a right Noetherian domain is an Ore domain. -/
theorem isOreDomain_of_isNoetherianRing (R : Type*) [Ring R] [IsDomain R]
    [IsNoetherianRing Rᵐᵒᵖ] : IsOreDomain R :=
  IsOreDomain.of_isNoetherianRing

/-- The opposite ring of a left Noetherian domain is an Ore domain. -/
theorem isOreDomain_op_of_isNoetherianRing (R : Type*) [Ring R] [IsDomain R]
    [IsNoetherianRing R] : IsOreDomain Rᵐᵒᵖ :=
  IsOreDomain.op_of_isNoetherianRing

/-- An Ore domain is exactly a domain such that the nonzero elements of the opposite ring form
an Ore set in the sense of Mathlib, whose Ore sets are those of common left multiples. -/
theorem isOreDomain_iff_nonempty_oreSet' (R : Type*) [Ring R] :
    IsOreDomain R ↔ IsDomain R ∧ Nonempty (OreLocalization.OreSet (Rᵐᵒᵖ)⁰) :=
  isOreDomain_iff_nonempty_oreSet

/-- The opposite ring of `R` is an Ore domain exactly when `R` is a domain whose nonzero
elements form an Ore set in the sense of Mathlib. -/
theorem isOreDomain_op_iff_nonempty_oreSet' (R : Type*) [Ring R] :
    IsOreDomain Rᵐᵒᵖ ↔ IsDomain R ∧ Nonempty (OreLocalization.OreSet R⁰) :=
  isOreDomain_op_iff_nonempty_oreSet

/-- In an Ore domain, nonzero elements have nonzero common right multiples. -/
theorem exists_common_right_multiple (R : Type*) [Ring R] (h : IsOreDomain R) (a b : R)
    (ha : a ≠ 0) (hb : b ≠ 0) : ∃ c d : R, a * c = b * d ∧ a * c ≠ 0 :=
  h.exists_common_right_multiple ha hb

/-- If the opposite ring is an Ore domain, nonzero elements have nonzero common left
multiples. -/
theorem exists_common_left_multiple (R : Type*) [Ring R] (h : IsOreDomain Rᵐᵒᵖ) (a b : R)
    (ha : a ≠ 0) (hb : b ≠ 0) : ∃ c d : R, c * a = d * b ∧ c * a ≠ 0 :=
  h.exists_common_left_multiple ha hb

/-- An Ore domain embeds in a division ring. -/
theorem exists_injective_ringHom_divisionRing (R : Type u) [Ring R] (h : IsOreDomain R) :
    ∃ (D : Type u) (_ : DivisionRing D) (f : R →+* D), Function.Injective f :=
  h.exists_injective_ringHom_divisionRing

end OreDomainSanity
