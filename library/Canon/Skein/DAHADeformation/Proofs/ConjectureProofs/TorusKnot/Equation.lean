/-
The equation that preservation by `T₀` at `t₁ = 1` puts on the symmetric part of a module.
-/
import Canon.Lemmas.DAHA.RankOne.AskeyWilsonAction

/-!
# The equation of `T₀` at `t₁ = 1`

Let `T₀` at `(1, t₂)`, with `t₂ - t₂⁻¹` a unit, map the image of a vector `x` of the symmetric
part into the module inside its localisation. Then
`((q⁻¹ - q) μ + q² (1, 1)_T - q⁻² (1, -1)_T) x` is a multiple of `(q² + q⁻² + 2) - μ²`, for the
meridian `μ`.

## Main results

* `ConjectureProofs.DAHA.exists_denominator_smul_eq`
-/

open Skein LaurentPolynomial

noncomputable section

namespace ConjectureProofs.DAHA

open _root_.DAHA.RankOne

variable {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R] {q : Rˣ} {M : Type*} [AddCommGroup M]
  [Module R M] {N : Type*} [AddCommGroup N] [Module R N] [Module (CrossedProduct R q) N]
  [IsScalarTower R (CrossedProduct R q) N]
  {ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R M} {η : M →ₗ[R] N}
  (hη : IsNonsymmetricModule ρ η)

include hη

/-- **The equation of `T₀` at `t₁ = 1`.** -/
theorem exists_denominator_smul_eq (hinj : Function.Injective (localizationMap q N)) {t₂ : Rˣ}
    (hκ : IsUnit ((t₂ : R) - ↑t₂⁻¹)) (x : M)
    (hpres : ∃ z, affineHeckeOperator q 1 t₂ • localizationMap q N (η x) = localizationMap q N z) :
    ∃ u : M, ((q : R) ^ 2 + ((q⁻¹ : Rˣ) : R) ^ 2 + 2) • u -
        ρ (QuantumTorus.threaded q detForm (1, 0))
          (ρ (QuantumTorus.threaded q detForm (1, 0)) u) =
      (((q⁻¹ : Rˣ) : R) - q) • ρ (QuantumTorus.threaded q detForm (1, 0)) x +
        (q : R) ^ 2 • ρ (QuantumTorus.threaded q detForm (1, 1)) x -
        ((q⁻¹ : Rˣ) : R) ^ 2 • ρ (QuantumTorus.threaded q detForm (1, -1)) x := by
  obtain ⟨π, -, hπ⟩ := exists_linearMap_retraction hη
  obtain ⟨z, hz⟩ := hpres
  obtain ⟨k, hk⟩ := hκ.exists_left_inv
  set m := η x with hm
  set w := m - (s q * Y q) • m with hw
  set den := evalX q (operatorDenominator q) with hden
  have hQ := evalX_smul_sub_eq q hinj hz
  rw [inv_one, Units.val_one, sub_self, operatorNumerator, mul_zero, zero_smul, zero_add, map_smul,
    T_zero, map_one, one_smul, smul_assoc, one_smul, ← hw, ← hden] at hQ
  set y := -k • (z - (s q * Y q) • m) with hy
  have hyw : den • y = w := by
    rw [hy, smul_comm, hQ, neg_smul, smul_neg, neg_neg, smul_smul, hk, one_smul]
  set Qb : R[T;T⁻¹] := ((q⁻¹ : Rˣ) : R) • T 1 - (q : R) • T (-1) with hQb
  set N' : R[T;T⁻¹] := C ((q : R) ^ 2 + ((q⁻¹ : Rˣ) : R) ^ 2) - T 2 - T (-2) with hN'
  -- the symmetric denominator
  have hfac : Qb * operatorDenominator q = N' := by
    have hu : ((q⁻¹ : Rˣ) : R) * q = 1 := Units.inv_mul q
    simp only [hN', hQb, operatorDenominator, LaurentPolynomial.smul_eq_C_mul, sub_mul, mul_sub,
      map_add, map_pow]
    have e : ∀ (a b : R) (i j : ℤ), C a * T i * (C b * T j) = C (a * b) * T (i + j) :=
      fun a b i j => by rw [map_mul, T_add]; ring
    rw [e, e, e, e, mul_comm (q : R) ((q⁻¹ : Rˣ) : R), hu, ← map_pow, ← map_pow]
    norm_num [T_zero, sq]
    ring
  have hinv : ∀ f : R[T;T⁻¹], s q * evalX q f = evalX q (LaurentPolynomial.invert f) * s q :=
    fun f => (evalX_invert_mul q (Multiplicative.ofAdd 1) rfl f).symm
  have hNi : LaurentPolynomial.invert N' = N' := by
    simp only [hN', map_sub, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, neg_neg]
    ring
  refine ⟨(2 : R) • π y, hη.1 ?_⟩
  rw [eta_meridian_sq hη, ← hN', map_smul, two_smul_eta_projection hπ, smul_add,
    ← mul_smul (evalX q N') (s q), show evalX q N' * s q = s q * evalX q N' by
      rw [hinv, hNi], mul_smul, ← hfac, map_mul, mul_smul, ← hden, hyw]
  -- both sides are elements of the torus applied to `η x`
  have hsY : (s q * Y q) • m = ofTorus q (QuantumTorus.e q detForm (-(0, 1))) • m := by
    rw [Y, s_mul_ofTorus, mul_smul, hm, s_smul_eta hη, QuantumTorus.sigma_e]
  have hsw : s q • evalX q Qb • w = den • (m - Y q • m) := by
    rw [← mul_smul, hinv, show LaurentPolynomial.invert Qb = operatorDenominator q by
      simp only [hQb, operatorDenominator, map_sub, map_smul, LaurentPolynomial.invert_T, neg_neg],
      mul_smul, hw, smul_sub (s q), hm, s_smul_eta hη, ← mul_smul, ← mul_assoc, s_mul_s, one_mul]
  rw [hsw, hw, hsY, map_sub η, map_add η, map_smul η, map_smul η, map_smul η, hη.2.2, hη.2.2,
    hη.2.2, ← hm, QuantumTorus.coe_threaded, QuantumTorus.coe_threaded, QuantumTorus.coe_threaded]
  have hmul : ∀ a b : ℤ × ℤ, ofTorus q (QuantumTorus.e q detForm a) •
      ofTorus q (QuantumTorus.e q detForm b) • m =
        ((q ^ (a.1 * b.2 - a.2 * b.1) : Rˣ) : R) •
          ofTorus q (QuantumTorus.e q detForm (a + b)) • m :=
    fun a b => by
      rw [← mul_smul, ← map_mul, QuantumTorus.e_mul_e, map_smul, smul_assoc]
      rfl
  simp only [hden, hQb, operatorDenominator, map_sub, map_smul, map_add, evalX_T, Y, smul_sub,
    sub_smul, add_smul, smul_assoc, hmul]
  norm_num [sq]
  simp only [smul_smul]
  abel

end ConjectureProofs.DAHA

end
