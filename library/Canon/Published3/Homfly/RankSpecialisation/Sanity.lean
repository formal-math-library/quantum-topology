/-
Tests for the specialisation of the HOMFLYPT parameters to sl_N.
-/
import Canon.Published3.Homfly.RankSpecialisation
import Canon.Published3.SLnSkein.Crossing.Sanity
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Tests for the specialisation of the HOMFLYPT parameters to `sl_N`
-/

namespace Published3.HomflyRank.Sanity

open MvPolynomial
open scoped LaurentPolynomial

variable {R : Type*} [CommRing R] (t : Rˣ) (N : ℕ)

theorem slSpecialisation_mk (p : Parameter) :
    slSpecialisation t N (.mk p) = slValue t N p := by
  rw [ParameterRing.mk, slSpecialisation, Ideal.Quotient.lift_mk, eval₂Hom_X']

/-- In the parameter ring `x` and `v` are invertible, and `z δ = v⁻¹ - v`. -/
theorem mk_relations :
    ParameterRing.mk (.x false) * .mk (.x true) = 1 ∧
      ParameterRing.mk (.v false) * .mk (.v true) = 1 ∧
      ParameterRing.mk .z * .mk .loop = .mk (.v true) - .mk (.v false) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [ParameterRing.mk, ← map_mul, ← map_sub, ← map_one (Ideal.Quotient.mk relations)] <;>
    refine Ideal.Quotient.eq.2 (Ideal.subset_span ?_) <;> simp

/-- The parameters `x^{±1}`, `v^{±1}` and `z` and the value `δ` of a loop generate the ring. -/
theorem adjoin_eq_top :
    Algebra.adjoin ℤ {ParameterRing.mk (.x false), .mk (.x true), .mk (.v false), .mk (.v true),
      .mk .z, .mk .loop} = (⊤ : Subalgebra ℤ ParameterRing) := by
  have h := congrArg (Subalgebra.map (Ideal.Quotient.mkₐ ℤ relations))
    (adjoin_range_X (R := ℤ) (σ := Parameter))
  rw [AlgHom.map_adjoin, Algebra.map_top,
    (AlgHom.range_eq_top _).2 (Ideal.Quotient.mkₐ_surjective _ _)] at h
  rw [eq_top_iff, ← h]
  refine Algebra.adjoin_mono ?_
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
  rcases p with (_ | _) | (_ | _) | _ | _ <;> simp [ParameterRing.mk]

/-- A homomorphism with the values `s^(-1/N)`, `s^(-N)`, `s - s⁻¹` and `[N]` at `x`, `v`, `z` and
`δ` is the specialisation. -/
theorem eq_slSpecialisation (φ : ParameterRing →+* R) (hx : φ (.mk (.x false)) = (t⁻¹ : Rˣ))
    (hv : φ (.mk (.v false)) = ((t ^ (N * N))⁻¹ : Rˣ))
    (hz : φ (.mk .z) = ((t ^ N : Rˣ) : R) - (((t ^ N)⁻¹ : Rˣ) : R))
    (hd : φ (.mk .loop) = QuantumGroup.qInt (t ^ N) N) : φ = slSpecialisation t N := by
  obtain ⟨h1, h2, -⟩ := mk_relations
  have h1 := congrArg φ h1
  have h2 := congrArg φ h2
  rw [map_mul, map_one, hx, Units.inv_mul_eq_iff_eq_mul, mul_one] at h1
  rw [map_mul, map_one, hv, Units.inv_mul_eq_iff_eq_mul, mul_one] at h2
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (by simp) fun p => ?_)
  refine Eq.trans ?_ (slSpecialisation_mk t N p).symm
  rcases p with (_ | _) | (_ | _) | _ | _ <;> simp only [slValue, homflyRankParameters, inv_inv]
  exacts [hx, h1, hv, h2, hz, hd]

/-- **The skein relation**: the crossing of the vector representation of quantum `sl_N` satisfies
the relation `x⁻¹ X₊ - x X₋ = z ‖` with the special values of the parameters. -/
theorem crossing_skein (u : Rˣ) (b : Bool) :
    slSpecialisation (u ^ 2) N (.mk (.x true)) • (SLnVector.crossing u N b b).val -
        slSpecialisation (u ^ 2) N (.mk (.x false)) • (SLnVector.crossing u N b b)⁻¹.val =
      slSpecialisation (u ^ 2) N (.mk .z) • 1 := by
  simp only [slSpecialisation_mk, slValue, homflyRankParameters, inv_inv, ← pow_mul]
  exact SLnVector.CrossingSanity.skein_relation u b

/-- The factor `x v⁻¹` of a positive curl is the twist of the vector representation, up to the
sign `(-1)^(N-1)`. -/
theorem curl_eq_twist (u : Rˣ) (hN : 0 < N) :
    slSpecialisation (u ^ 2) N (.mk (.x false) * .mk (.v true)) =
      (-1) ^ (N - 1) * (SLnVector.twist u N : R) := by
  have h1 : 2 * (N * N) = 2 + 2 * (N ^ 2 - 1) := by
    have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN
    zify [this]
    ring
  have h2 : (u ^ 2)⁻¹ * (u ^ 2) ^ (N * N) = (-1) ^ (N - 1) * SLnVector.twist u N := by
    rw [← pow_mul, h1, pow_add, inv_mul_cancel_left, SLnVector.twist, ← mul_assoc,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [map_mul, slSpecialisation_mk, slSpecialisation_mk, slValue, slValue, ← Units.val_mul,
    homflyRankParameters, inv_inv, h2]
  simp

private theorem isUnit_T_zpow (k : ℤ) :
    (((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      LaurentPolynomial.T k := by
  have key : ∀ m : ℕ, (((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ (m : ℤ) : ℤ[T;T⁻¹]ˣ) :
      ℤ[T;T⁻¹]) = LaurentPolynomial.T m := fun m => by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec, LaurentPolynomial.T_pow, mul_one]
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact key m
  · rw [zpow_neg]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [key, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

/-- The case of the sources, with values in the Laurent polynomials in `T = s^(1/N)`: the parameter
`x` goes to `T⁻¹`, and a trivial loop to `T^(N(N-1)) + T^(N(N-3)) + ⋯ + T^(N(1-N))`. -/
theorem laurent_values :
    slSpecialisation (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit N (.mk (.x false)) =
        LaurentPolynomial.T (-1) ∧
      slSpecialisation (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit N (.mk .loop) =
        ∑ i ∈ Finset.range N, LaurentPolynomial.T (N * ((N : ℤ) - 1 - 2 * i)) := by
  constructor
  · rw [slSpecialisation_mk, slValue, homflyRankParameters, ← zpow_neg_one, isUnit_T_zpow]
  · rw [slSpecialisation_mk, slValue, homflyRankParameters, QuantumGroup.qInt_natCast]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [← zpow_natCast, ← zpow_mul, isUnit_T_zpow]

/-- The values for `N = 2` and `s^(1/2) = 2`. -/
theorem two_values :
    slSpecialisation (Units.mk0 (2 : ℚ) two_ne_zero) 2 (.mk (.x false)) = 1 / 2 ∧
      slSpecialisation (Units.mk0 (2 : ℚ) two_ne_zero) 2 (.mk (.v false)) = 1 / 16 ∧
      slSpecialisation (Units.mk0 (2 : ℚ) two_ne_zero) 2 (.mk .z) = 15 / 4 ∧
      slSpecialisation (Units.mk0 (2 : ℚ) two_ne_zero) 2 (.mk .loop) = 17 / 4 := by
  simp only [slSpecialisation_mk, slValue, homflyRankParameters, Nat.cast_ofNat,
    QuantumGroup.qInt_two]
  norm_num

end Published3.HomflyRank.Sanity
