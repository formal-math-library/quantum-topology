/-
Tests of the coloured Jones value at the root of unity.
-/
import Canon.QuantumHyperbolic.StateSum.JonesValue
import Canon.ColoredJones.OfLink.Sanity
import Canon.Kashaev.OfLink.Sanity
import Canon.Lemmas.ColoredJones.Invariance

/-!
# Tests of the coloured Jones value at the root of unity

The number `J_N` is `1` on the unknot and for `N = 1`, is the value at `q = exp (2πi / N)` of the
polynomial of a braid word, and is Kashaev's invariant (Murakami and Murakami); the mirror image
has the complex conjugate.  It is `-3` at `N = 2` and `1 + 6ω`, `ω = exp (2πi / 3)`, at `N = 3` on
the right-handed trefoil, the other value on the left-handed one, and `5`, `13` on the
figure-eight knot.
-/

noncomputable section Tests

open scoped Manifold Real

open Complex LaurentPolynomial Braid

namespace QuantumHyperbolic.JonesValueTest

variable {k : ℕ}

/-- The root `q^{1/4} = exp (πi / (2N))` has fourth power `exp (2πi / N)`. -/
theorem quarterRoot_pow_four (N : ℕ) :
    exp (π * I / (2 * N)) ^ 4 = exp (2 * π * I / N) := by
  rw [← exp_nat_mul]
  congr 1
  rcases eq_or_ne (N : ℂ) 0 with h | h
  · simp [h]
  · push_cast
    field_simp
    ring

/-- For a braid word that presents the link, it is the value of the word's normalised polynomial
at `T⁻¹ = exp (-πi / (2N))`, the variable of the word's polynomial being the inverse one. -/
theorem jonesValue_eq_normalized
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)} {m : ℕ}
    {w : List (Fin (m - 1) × Bool)} (h : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (hL : L₀.toSphere.IsotopicB L) (N : ℕ) :
    jonesValue L N = eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (exp (π * I / (2 * N))) (exp_ne_zero _))⁻¹ (ColoredJones.normalized N m w) := by
  rw [jonesValue, ColoredJones.eval₂_ofLink h hL]

/-- It is Kashaev's invariant, by the theorem of Murakami and Murakami. -/
theorem jonesValue_eq_kashaev
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)) {N : ℕ}
    (hN : N ≠ 0) : jonesValue L N = Kashaev.ofLink L N := by
  rw [Kashaev.OfLinkSanity.ofLink_eq_eval₂_coloredJones hN L, jonesValue]
  refine congrArg (fun u => eval₂ (Int.castRingHom ℂ) u _) (Units.ext ?_)
  rw [Units.val_mk0, Units.val_mk0]
  congr 1
  ring

/-- The mirror image has the complex conjugate value. -/
theorem jonesValue_mirror (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1))
    {N : ℕ} (hN : N ≠ 0) :
    jonesValue L₀.mirror.toSphere N = starRingEnd ℂ (jonesValue L₀.toSphere N) := by
  rw [jonesValue_eq_kashaev _ hN, jonesValue_eq_kashaev _ hN, Kashaev.OfLinkSanity.ofLink_mirror]

/-- It depends on the link up to isotopy only. -/
theorem jonesValue_eq_of_isotopic
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    (h : L.IsotopicB L') (N : ℕ) : jonesValue L N = jonesValue L' N := by
  rw [jonesValue, jonesValue, ColoredJones.OfLinkSanity.ofLink_eq_of_isotopic h]

/-- The unknot has the value `1` for every `N ≥ 1`. -/
theorem jonesValue_unknot {N : ℕ} (hN : N ≠ 0) : jonesValue Knot.unknot.toSphere N = 1 := by
  rw [jonesValue_eq_kashaev _ hN, Kashaev.OfLinkSanity.ofLink_unknot hN]

/-- For `N = 1` every link has the value `1`. -/
theorem jonesValue_one
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)) :
    jonesValue L 1 = 1 := by
  rw [jonesValue_eq_kashaev _ one_ne_zero, Kashaev.OfLinkSanity.ofLink_one]

/-- For the colour `0`, outside the source's range, every link has the value `0`. -/
theorem jonesValue_zero
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)) :
    jonesValue L 0 = 0 := by
  rw [jonesValue, ColoredJones.OfLinkSanity.ofLink_zero, map_zero]

/-- In the variable `q` the right-handed trefoil has `q⁻¹ + q⁻³ - q⁻⁴` for colour 2, at `q = -1`
this is `-3`. -/
theorem jonesValue_rightTrefoil_two :
    ColoredJones.ofLink Knot.rightTrefoil.toSphere 2 = T (-4) + T (-12) - T (-16) ∧
      jonesValue Knot.rightTrefoil.toSphere 2 = -3 := by
  refine ⟨ColoredJones.OfLinkSanity.ofLink_rightTrefoil_two, ?_⟩
  rw [jonesValue_eq_kashaev _ two_ne_zero, Kashaev.OfLinkSanity.ofLink_rightTrefoil_two]

/-- The square of `exp (πi / 3)` is `ω`. -/
theorem s_three_sq : Kashaev.s 3 ^ 2 = exp (2 * π * I / 3) := by
  rw [Kashaev.s, ← exp_nat_mul]
  congr 1
  push_cast
  ring

/-- At `N = 3` the right-handed trefoil has `1 + 6ω`, `ω = exp (2πi / 3)`. -/
theorem jonesValue_rightTrefoil_three :
    jonesValue Knot.rightTrefoil.toSphere 3 = 1 + 6 * exp (2 * π * I / 3) := by
  rw [jonesValue_eq_kashaev _ three_ne_zero, Kashaev.OfLinkSanity.ofLink_rightTrefoil_three,
    s_three_sq]

/-- The left-handed trefoil has another value at `N = 3`: the orientation of space is seen. -/
theorem jonesValue_trefoil_ne :
    jonesValue Knot.leftTrefoil.toSphere 3 ≠ jonesValue Knot.rightTrefoil.toSphere 3 := by
  rw [jonesValue_eq_kashaev _ three_ne_zero, jonesValue_eq_kashaev _ three_ne_zero]
  exact fun h => Kashaev.OfLinkSanity.ofLink_rightTrefoil_ne.2 h.symm

/-- Links are divided by one unknot only: two unlinked circles have `0` for every `N ≥ 2`, and the
positive Hopf link has `q^{-1/2} + q^{-5/2}` for colour 2, so `-2i` at `q^{1/2} = i`. -/
theorem jonesValue_links :
    (∀ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      IsClosedBraid ([] : List (Fin (2 - 1) × Bool)) L₀ →
        ∀ N, 2 ≤ N → jonesValue L₀.toSphere N = 0) ∧
      ∀ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
        IsClosedBraid ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) L₀ →
          jonesValue L₀.toSphere 2 = -2 * I := by
  refine ⟨fun L₀ h N hN => ?_, fun L₀ h => ?_⟩
  · rw [jonesValue_eq_kashaev _ (by omega), (Kashaev.OfLinkSanity.ofLink_unlink hN).2 L₀ h]
  · rw [jonesValue_eq_kashaev _ two_ne_zero, Kashaev.OfLinkSanity.ofLink_hopf_two.2 L₀ h]

/-- The figure-eight knot has the values `5` and `13` at `N = 2, 3`. -/
theorem jonesValue_figureEight :
    jonesValue Knot.figureEight.toSphere 2 = 5 ∧ jonesValue Knot.figureEight.toSphere 3 = 13 := by
  rw [jonesValue_eq_kashaev _ two_ne_zero, jonesValue_eq_kashaev _ three_ne_zero]
  exact Kashaev.OfLinkSanity.ofLink_figureEight_two_three

end QuantumHyperbolic.JonesValueTest

end Tests
