import Canon.Published.Associator.HexagonSide
import Canon.Associator.Hexagon.Sanity

/-!
# Tests for the right-hand side of the hexagon relation

For a series with the two-cycle relation the two hexagon equations say that the expression is an
exponential at the chords `t₁₂`, `t₂₃`, `t₁₃` and at `t₂₃`, `t₁₂`, `t₁₃`.  This holds for the
Knizhnik–Zamolodchikov associator with the scalar `2 π i`; the series `1` gives a product of two
exponentials, which need not be the exponential of the sum.
-/

namespace Published.Associator.HexagonSideSanity

open PowerSeries ChordDiagram _root_.Associator _root_.Associator.DrinfeldSanity

section General

variable {k : Type*} [CommRing k] {S : Type*} [Ring S] [Algebra k S]
  {φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}

/-- The two-cycle relation for the variables gives it for any two elements of an algebra. -/
theorem eval_mul_eval_eq_one
    (h : eval φ (FreeAlgebra.ι k (1 : Fin 2)) (FreeAlgebra.ι k (0 : Fin 2)) *
      eval φ (FreeAlgebra.ι k (0 : Fin 2)) (FreeAlgebra.ι k (1 : Fin 2)) = 1) (a b : S) :
    eval φ a b * eval φ b a = 1 := by
  have h' := congrArg (PowerSeries.map (FreeAlgebra.lift k ![b, a]).toRingHom) h
  rwa [map_mul, map_one, DrinfeldSanity.map_eval, DrinfeldSanity.map_eval,
    FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply] at h'

/-- For a series with the two-cycle relation the inverse of a value is the value at the exchanged
elements. -/
theorem inverse_eval_eq
    (h : eval φ (FreeAlgebra.ι k (1 : Fin 2)) (FreeAlgebra.ι k (0 : Fin 2)) *
      eval φ (FreeAlgebra.ι k (0 : Fin 2)) (FreeAlgebra.ι k (1 : Fin 2)) = 1) (a b : S) :
    Ring.inverse (eval φ a b) = eval φ b a :=
  Ring.inverse_unit ⟨eval φ a b, eval φ b a, eval_mul_eval_eq_one h a b, eval_mul_eval_eq_one h b a⟩

variable [Algebra ℚ k]

/-- For a series with the two-cycle relation the two hexagon equations are
`exp(μ (t₁₃ + t₂₃) / 2) = H(t₁₂, t₂₃, t₁₃)` and `exp(μ (t₁₂ + t₁₃) / 2) = H(t₂₃, t₁₂, t₁₃)`, where
`H` is the right-hand side. -/
theorem satisfiesHexagons_iff (μ : k)
    (h : eval φ (FreeAlgebra.ι k (1 : Fin 2)) (FreeAlgebra.ι k (0 : Fin 2)) *
      eval φ (FreeAlgebra.ι k (0 : Fin 2)) (FreeAlgebra.ι k (1 : Fin 2)) = 1) :
    SatisfiesHexagons μ φ ↔
      expSeries ((2⁻¹ : ℚ) • μ) (HorizontalAlgebra.chord k (0 : Fin 3) 2 (by decide) +
          HorizontalAlgebra.chord k (1 : Fin 3) 2 (by decide)) =
        hexagonSide μ φ (HorizontalAlgebra.chord k (0 : Fin 3) 1 (by decide))
          (HorizontalAlgebra.chord k (1 : Fin 3) 2 (by decide))
          (HorizontalAlgebra.chord k (0 : Fin 3) 2 (by decide)) ∧
      expSeries ((2⁻¹ : ℚ) • μ) (HorizontalAlgebra.chord k (0 : Fin 3) 1 (by decide) +
          HorizontalAlgebra.chord k (0 : Fin 3) 2 (by decide)) =
        hexagonSide μ φ (HorizontalAlgebra.chord k (1 : Fin 3) 2 (by decide))
          (HorizontalAlgebra.chord k (0 : Fin 3) 1 (by decide))
          (HorizontalAlgebra.chord k (0 : Fin 3) 2 (by decide)) := by
  unfold SatisfiesHexagons hexagonSide
  rw [inverse_eval_eq h, inverse_eval_eq h, inverse_eval_eq h]

/-- For a Drinfeld associator with parameter `μ` the expression at `A`, `B`, `-A - B` is the
inverse of `exp(μ A / 2)`. -/
theorem expSeries_mul_hexagonSide {μ : k} (h : IsDrinfeldAssociator μ φ) :
    expSeries ((2⁻¹ : ℚ) • μ) (FreeAlgebra.ι k (0 : Fin 2)) *
      hexagonSide μ φ (FreeAlgebra.ι k (0 : Fin 2)) (FreeAlgebra.ι k (1 : Fin 2))
        (-FreeAlgebra.ι k (0 : Fin 2) - FreeAlgebra.ι k (1 : Fin 2)) = 1 := by
  unfold hexagonSide
  simpa only [mul_assoc] using h.hexagon

/-- For a Drinfeld associator with parameter `μ` the term of degree two of the expression is
`(μ² / 8) (c² + 2 c b + b²) + (μ² / 24) ([c, a] + [b, c] + [a, b])`. -/
theorem coeff_two_hexagonSide {μ : k} (h : IsDrinfeldAssociator μ φ) (a b c : S) :
    coeff 2 (hexagonSide μ φ a b c) =
      ((8⁻¹ : ℚ) • μ ^ 2) • (c ^ 2 + 2 • (c * b) + b ^ 2) +
        ((24⁻¹ : ℚ) • μ ^ 2) • (c * a - a * c + (b * c - c * b) + (a * b - b * a)) := by
  have hE := fun x : S => coeff_low_expSeries ((2⁻¹ : ℚ) • μ) x
  have hΦ := fun x y : S => coeff_low_eval h (component_two_of_isDrinfeldAssociator h) x y
  have h5 := (coeff_low_mul (coeff_low_mul (coeff_low_mul (coeff_low_mul (hΦ c a) (hE c))
    (hΦ b c)) (hE b)) (hΦ a b)).2.2
  unfold hexagonSide
  rw [h5]
  have e8 : algebraMap ℚ k 2⁻¹ * ((2⁻¹ : ℚ) • μ) ^ 2 = (8⁻¹ : ℚ) • μ ^ 2 := by
    rw [smul_pow, ← Algebra.smul_def, smul_smul]
    norm_num
  have e4 : ((2⁻¹ : ℚ) • μ) * ((2⁻¹ : ℚ) • μ) = 2 * (8⁻¹ : ℚ) • μ ^ 2 := by
    rw [smul_mul_smul_comm, ← pow_two μ, two_mul, ← add_smul]
    norm_num
  simp only [e8, zero_mul, mul_zero, add_zero, zero_add, smul_mul_smul_comm, e4]
  module

/-- For the series `1` the expression is `exp(μ c / 2) exp(μ b / 2)`. -/
theorem hexagonSide_one (μ : k) (a b c : S) :
    hexagonSide μ (1 : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) a b c =
      expSeries ((2⁻¹ : ℚ) • μ) c * expSeries ((2⁻¹ : ℚ) • μ) b := by
  unfold hexagonSide
  rw [eval_one, eval_one, eval_one, one_mul, mul_one, mul_one]

/-- For the scalar `0` the expression is `φ(c, a) φ(b, c) φ(a, b)`. -/
theorem hexagonSide_zero (a b c : S) :
    hexagonSide (0 : k) φ a b c = eval φ c a * eval φ b c * eval φ a b := by
  have h0 : ∀ x : S, expSeries (0 : k) x = 1 := fun x => by
    ext n
    rw [coeff_expSeries, coeff_one]
    rcases n with _ | n <;> simp
  unfold hexagonSide
  rw [smul_zero, h0, h0, mul_one, mul_one]

/-- Algebra maps carry the expression to the one at the images. -/
theorem map_hexagonSide {S' : Type*} [Ring S'] [Algebra k S'] (g : S →ₐ[k] S') (μ : k)
    (a b c : S) :
    PowerSeries.map g.toRingHom (hexagonSide μ φ a b c) = hexagonSide μ φ (g a) (g b) (g c) := by
  unfold hexagonSide
  simp only [map_mul, DrinfeldSanity.map_eval, Associator.map_expSeries]

end General

/-- For the Knizhnik–Zamolodchikov associator the expression with `2 π i` at `t₁₂`, `t₂₃`, `t₁₃`
is `exp(π i (t₁₃ + t₂₃))`. -/
theorem hexagonSide_kz :
    hexagonSide (2 * (Real.pi : ℂ) * Complex.I) KZ.phi
        (HorizontalAlgebra.chord ℂ (0 : Fin 3) 1 (by decide))
        (HorizontalAlgebra.chord ℂ (1 : Fin 3) 2 (by decide))
        (HorizontalAlgebra.chord ℂ (0 : Fin 3) 2 (by decide)) =
      expSeries ((Real.pi : ℂ) * Complex.I)
        (HorizontalAlgebra.chord ℂ (0 : Fin 3) 2 (by decide) +
          HorizontalAlgebra.chord ℂ (1 : Fin 3) 2 (by decide)) := by
  have h := ((satisfiesHexagons_iff _ isDrinfeldAssociator_kz.swap_mul).1
    HexagonSanity.satisfiesHexagons_kz).1
  rw [← h]
  congr 1
  rw [Rat.smul_def]
  push_cast
  ring

/-- At two elements that do not commute the series `1` does not give the exponential of the
sum. -/
theorem hexagonSide_one_ne :
    hexagonSide (2 : ℂ) 1 (0 : Matrix (Fin 2) (Fin 2) ℂ) !![0, 1; 0, 0] !![0, 0; 1, 0] ≠
      expSeries (1 : ℂ) (!![0, 1; 0, 0] + !![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  rw [hexagonSide_one] at h
  have h2 := congrArg (coeff 2) h
  simp [PowerSeries.coeff_mul, coeff_expSeries, Finset.Nat.antidiagonal_succ, pow_two] at h2

end Published.Associator.HexagonSideSanity
