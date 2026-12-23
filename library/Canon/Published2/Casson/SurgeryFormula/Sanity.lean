/-
Tests for the change of Casson's invariant under `1/n` surgery.
-/
import Canon.Alexander.NormalizedPolynomial.Sanity
import Canon.Casson.SurgeryFormula.Sanity
import Canon.Published2.Casson.SurgeryFormula

/-!
# Tests for the change of Casson's invariant

* A knot of the 3-sphere has exactly one change `n/2 · Δ''(1)` for each `n`.
* Values for the unknot, the trefoil and the torus knot `T(2, 5)`.
* The change is additive in `n` and depends on the complement alone.
* An invariant that obeys Casson's surgery formula changes by it.
-/

namespace Published2.Casson.SurgeryFormulaSanity

open scoped Manifold ContDiff LaurentPolynomial
open Alexander.NormalizedPolynomialSanity LaurentPolynomial Manifold3

section Change

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {n m d e : ℤ}

/-- Property. The normalised Alexander polynomial is no choice: a knot has at most one. -/
theorem isSurgeryChange_iff {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) :
    IsSurgeryChange K n d ↔
      2 * d = n * eval₂ (RingHom.id ℤ) 1 (derivative (derivative Δ)) := by
  refine ⟨?_, fun h => ⟨Δ, hΔ, h⟩⟩
  rintro ⟨Δ', hΔ', h⟩
  rwa [eq_of_isNormalizedAlexanderPolynomial hΔ hΔ']

/-- Property. In terms of the coefficients of `Δ = a₀ + ∑_{k > 0} a_k (T ^ k + T ^ (-k))`, the
change is `n` times the sum of the numbers `k² a_k`. -/
theorem isSurgeryChange_iff_coeff {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) :
    IsSurgeryChange K n d ↔ d = n * Δ.coeff.sum fun k a => if 0 < k then k ^ 2 * a else 0 := by
  rw [isSurgeryChange_iff hΔ,
    eval₂_one_derivative_derivative_of_isNormalizedAlexanderPolynomial hΔ, mul_left_comm]
  omega

/-- Property. The surgeries with the coefficients `1/n` and `1/m` change the invariant by numbers
whose sum is the change for `1/(n + m)`. -/
theorem isSurgeryChange_add (h : IsSurgeryChange K n d) (h' : IsSurgeryChange K m e) :
    IsSurgeryChange K (n + m) (d + e) := by
  obtain ⟨Δ, hΔ, h⟩ := h
  rw [isSurgeryChange_iff hΔ] at h' ⊢
  linear_combination h + h'

/-- Property. The change depends on the complement of the knot alone. -/
theorem isSurgeryChange_iff_of_homeomorph {M' : Type*} [TopologicalSpace M'] [T2Space M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {K' : Knot.Link (𝓡 3) M' 1}
    (Φ : K.complement ≃ₜ K'.complement) : IsSurgeryChange K n d ↔ IsSurgeryChange K' n d :=
  exists_congr fun Δ => and_congr_left' (and_congr_left'
    (Alexander.isAlexanderPolynomial_iff_of_homeomorph Φ Δ))

end Change

/-- Property. For a knot of the 3-sphere and an integer `n` there is exactly one change. -/
theorem existsUnique_isSurgeryChange
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℤ) :
    ∃! d : ℤ, IsSurgeryChange K n d := by
  obtain ⟨Δ, hΔ, -⟩ :=
    existsUnique_isNormalizedAlexanderPolynomial_knot K
  exact ⟨_, (isSurgeryChange_iff_coeff hΔ).2 rfl, fun d h => (isSurgeryChange_iff_coeff hΔ).1 h⟩

/-- Value. The surgeries on the unknot do not change Casson's invariant. -/
theorem isSurgeryChange_unknot_iff {n d : ℤ} :
    IsSurgeryChange Knot.unknot.toSphere n d ↔ d = 0 := by
  have hΔ := (isNormalizedAlexanderPolynomial_unknot_iff 1).2 rfl
  rw [isSurgeryChange_iff hΔ, eval₂_one_derivative_derivative_of_unknot hΔ]
  omega

/-- Value. The `1/n` surgery on the trefoil changes Casson's invariant by `n`. -/
theorem isSurgeryChange_trefoil_iff (h : Int.gcd 2 3 = 1) {n d : ℤ} :
    IsSurgeryChange (Knot.torusKnot 2 3 h) n d ↔ d = n := by
  have hΔ := (isNormalizedAlexanderPolynomial_trefoil_iff h _).2 rfl
  rw [isSurgeryChange_iff hΔ, eval₂_one_derivative_derivative_of_trefoil h hΔ]
  omega

/-- Value. The `1/n` surgery on the torus knot `T(2, 5)` changes Casson's invariant by `3 n`. -/
theorem isSurgeryChange_torusKnot_two_five_iff (h : Int.gcd 2 5 = 1) {n d : ℤ} :
    IsSurgeryChange (Knot.torusKnot 2 5 h) n d ↔ d = 3 * n := by
  have hΔ := (isNormalizedAlexanderPolynomial_torusKnot_two_five_iff h _).2 rfl
  rw [isSurgeryChange_iff hΔ, eval₂_one_derivative_derivative_of_torusKnot_two_five h hΔ]
  omega

/-- Link. An invariant of homology spheres that obeys Casson's surgery formula changes under the
surgery with coefficient `1/n` by this number. -/
theorem sub_eq_of_isSurgeryChange {lam : HomologySphereClass → ℤ}
    (h : _root_.Casson.ObeysSurgeryFormula lam) {M N : BordismB.ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier) (hN : IsIntegralHomologySphere (𝓡 3) N.carrier)
    {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K} {n d : ℤ}
    (hs : DehnSurgery.IsReciprocalSurgery M.orientation T n N.orientation)
    (hd : IsSurgeryChange K n d) :
    lam (HomologySphereClass.mk N hN) - lam (HomologySphereClass.mk M hM) = d := by
  obtain ⟨Δ, hΔ, hd⟩ := hd
  have h1 := _root_.Casson.SurgeryFormulaSanity.two_mul_sub_eq_mul_of_surgery h M N hM hN T hs.1
    hs.2.2.1 hΔ n hs.2
  omega

end Published2.Casson.SurgeryFormulaSanity
