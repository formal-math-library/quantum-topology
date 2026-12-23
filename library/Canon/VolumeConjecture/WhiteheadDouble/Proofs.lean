import Canon.VolumeConjecture.WhiteheadDouble.Proofs.EveryTwist
import Canon.VolumeConjecture.WhiteheadDouble.Statements

/-!
# The volume conjecture for Whitehead doubles of torus knots: proof

The theorem holds for doubles with every number of full twists; here for none.
-/

open scoped Manifold

namespace VolumeConjecture

/-- The volume conjecture for untwisted Whitehead doubles of the torus knots `T(2, b)`.

Route: as in Zheng's proof, cabling writes the coloured Jones polynomials of the double through
those of the companion in odd colours (`TwistedDouble.coloredJones_eq_sum_twistedCoeff`), Morton's
formula gives these (`Canon.TorusKnotJones.coloredJones_eq_mortonSum`), and at the roots of unity
the sums grow at the rate `8 Λ(π/4)` (`TwistedDouble.eventually_ne_zero_and_tendsto_log`), the
volume of the Whitehead link
(`Canon.WhiteheadOctagon.hasHyperbolicVolume_openPart_diff_whiteheadPattern`) and of the complement
of the double (`TwistedDouble.hasJSJVolume_complement`). Departures: the bounds on the sums are
proved directly, and for every number of twists
(`TwistedDouble.eventually_ne_zero_and_tendsto_jsjVolume`); the Whitehead link is glued from ideal
tetrahedra; the simplicial volume is read through a torus decomposition built by hand, all
decompositions having one volume (`Manifold3.jsjVolume_eq_of_hasJSJVolume`). -/
theorem volumeConjecture_whiteheadDouble_proved (b : ℤ) (h : Int.gcd 2 b = 1) (hb : 3 ≤ |b|)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ∃ ε : Bool,
      Knot.IsWhiteheadDouble (Manifold.sphereOrientation 3) (Knot.torusKnot 2 b h) 0 ε K) :
    (∀ᶠ N : ℕ in Filter.atTop,
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (ColoredJones.ofLink K N) ≠ 0) ∧
      Filter.Tendsto
        (fun N : ℕ =>
          ((2 * Real.pi / N *
            Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4))
                (Complex.exp_ne_zero _))
              (ColoredJones.ofLink K N)‖ : ℝ) : EReal))
        Filter.atTop
        (nhds ((Manifold3.jsjVolume ↥K.complement : ENNReal) : EReal)) :=
  hK.elim fun _ hK => TwistedDouble.eventually_ne_zero_and_tendsto_jsjVolume h hb hK

end VolumeConjecture
