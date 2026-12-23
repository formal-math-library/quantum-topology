import Canon.VolumeConjecture.SixOne.Statements
import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.Bridge.Proofs.Knot.SmallTwistKnots
import Canon.Bridge.Proofs.KnotPolynomial.Kashaev
import Canon.Other.Proofs.KnotPolynomial.VolumeConjecture.Proofs.SixOne

/-!
# The volume conjecture for the knot `6₁`: proof

A knot `6₁` of the 3-sphere is the image of a knot of space that is `6₁` in period one; the
hyperbolic volume of its complement and the growth of the coloured Jones values of its diagrams
are known there, and both are carried back to the knot of the sphere.
-/

open scoped Manifold
open Filter

namespace VolumeConjecture

/-- The volume conjecture for the knot `6₁`: it is hyperbolic, its Kashaev invariants are the
values of its coloured Jones polynomials at `exp (2πi/N)`, they are nonzero for large `N`, and
`2π` times the limit of `log |⟨K⟩_N| / N` is the volume of the complement.

Route: the source only quotes the result; the proof is the saddle point method of Ohtsuki and
Yokota, for a knot of space with a diagram of `6₁`. What they cite is here: Kashaev's double sum
(`Canon.SixOne.norm_reducedColoredJonesValue`); Faddeev's quantum dilogarithm, which interpolates
its terms (`Canon.SixOne.summand_eq`); the saddle point method
(`Canon.SixOne.exists_tendsto_rectangleIntegral`), so that the values of the diagrams grow by
`Canon.SixOne.eventually_ne_zero_and_tendsto_log_reducedColoredJonesValue`; and the hyperbolic
structure at the saddle (Thurston, Yokota), four ideal tetrahedra with the right volume
(`Canon.SixOne.nonempty_compl_homeomorph_gluing`,
`Canon.SixOne.IsSaddle.hasHyperbolicVolume_gluing`). Departures: the sum becomes an integral by
moving contours (`Canon.SixOne.exists_norm_rectangleSum_sub_le`), not by Poisson summation; the
tetrahedra come from moves on triangulations (not proved here). That `⟨K⟩_N` is a value of `J_N` is the
theorem of Murakami and Murakami (`Kashaev.ofLink_eq_eval₂_ofLink`). The knot of the 3-sphere is
isotopic to the image of such a knot (`Knot.IsSixOne.exists_isotopicB_toSphere`), which carries over
the values (`Kashaev.ofLink_eq_reducedColoredJonesValue`), hyperbolicity and volume
(`Knot.Link.isHyperbolic_and_volume_of_toPeriodOne`). -/
theorem volumeConjecture_sixOne_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsSixOne K) :
    K.IsHyperbolic ∧
      (∀ N : ℕ, 2 ≤ N →
        Kashaev.ofLink K N =
          LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
            (ColoredJones.ofLink K N)) ∧
      (∀ᶠ N : ℕ in Filter.atTop, Kashaev.ofLink K N ≠ 0) ∧
      ∃ L : ℝ,
        Filter.Tendsto (fun N : ℕ => Real.log ‖Kashaev.ofLink K N‖ / N)
          Filter.atTop (nhds L) ∧
        ((2 * Real.pi * L : ℝ) : EReal) =
          ((Hyperbolic.volume ↥K.complement : ENNReal) : EReal) := by
  obtain ⟨K₀, hiso, hK₀⟩ := hK.exists_isotopicB_toSphere
  obtain ⟨x₀, y₀, hs⟩ := Canon.SixOne.exists_saddle
  obtain ⟨e⟩ := Canon.SixOne.nonempty_compl_homeomorph_gluing hK₀ hs.isShape
  obtain ⟨hhyp, hvol⟩ := Knot.Link.isHyperbolic_and_volume_of_toPeriodOne hiso
    (hs.hasHyperbolicVolume_gluing.congr e.symm)
  obtain ⟨m, w, h⟩ := ColoredJones.exists_isClosure_mk K₀
  obtain ⟨h₀, hlim⟩ := Canon.SixOne.eventually_ne_zero_and_tendsto_log_reducedColoredJonesValue hs
    hK₀ h.closureDiagram_represents
  have he : ∀ᶠ N : ℕ in atTop, Kashaev.ofLink K N =
      (Canon.BraidWord.closureDiagram w).reducedColoredJonesValue N
        (2 * Real.pi * Complex.I / N) :=
    (eventually_ne_atTop 0).mono fun N hN =>
      Kashaev.ofLink_eq_reducedColoredJonesValue hiso h.closureDiagram_represents hN
  refine ⟨hhyp, fun N hN => Kashaev.ofLink_eq_eval₂_ofLink K (by omega), ?_,
    (Canon.SixOne.potential x₀ y₀).re, ?_, ?_⟩
  · filter_upwards [h₀, he] with N hN e' using e' ▸ hN
  · have h2 := hlim.const_mul (2 * Real.pi)⁻¹
    rw [inv_mul_cancel_left₀ (by positivity)] at h2
    refine h2.congr' ?_
    filter_upwards [he] with N e'
    rw [e', inv_mul_cancel_left₀ (by positivity)]
  · rw [hvol, EReal.coe_ennreal_ofReal, max_eq_left hs.hasHyperbolicVolume_gluing.1]

end VolumeConjecture
