/-
Statement of the general volume conjecture.
-/
import Canon.ColoredJones.OfLink
import Canon.Knot.Complement
import Canon.Manifold3.GeometricVolume
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Data.EReal.Inv

/-!
# The general volume conjecture: statement

The general volume conjecture, which Murakami and Murakami proposed for every knot, relates the
growth of the coloured Jones polynomials of a knot at the roots of unity `exp (2πi/N)` to the volume
of the knot complement: the sum of the hyperbolic volumes of the hyperbolic pieces of its torus
decomposition.

A knot is a smooth knot `K` in the 3-sphere, the unit sphere of `ℝ⁴`.  Its coloured Jones
polynomial `J_N(K)` is `ColoredJones.ofLink K N`, a Laurent polynomial in the variable `q^{1/4}`.

* `VolumeConjecture.generalVolumeConjecture`: the conjecture
  `2π limsup log |J_N(K; exp (2πi/N))| / N = Vol(S³ ∖ K)` for all knots.

The statement usually called the volume conjecture is Kashaev's, for hyperbolic knots:
`VolumeConjecture.kashaevVolumeConjecture`.
-/

open scoped Manifold

namespace VolumeConjecture

/-- **General volume conjecture.** Let `K` be a knot in the 3-sphere and let `J_N(K; t)` be its
coloured Jones polynomial for the `N`-dimensional representation, with value `1` on the unknot.
Then `2π` times the upper limit of `log |J_N(K; exp (2πi/N))| / N` as `N → ∞` is the volume of the
complement of `K`: the sum of the hyperbolic volumes of the hyperbolic pieces of its torus
decomposition.  In detail: the upper limit is a real number `L` and `2πL` is the volume, which is
finite.

The sequence need not converge for every knot: for a cable of a sum of two figure-eight knots the
odd and the even `N` have different growth rates.  That cable is not a hyperbolic knot, so Kashaev's
conjecture is not affected.

Catalogue: qt-thm-volume-conjecture
Convention: upper limit for all knots. Lean gives a counterexample to our formal reading of the limit printed for all knots (Hang first; no mathematician has checked it): on the (2,1)-cable of 4₁ # 4₁ odd and even N grow differently, as V_N ⊗ V_N contains V_N for odd N only. J_N(K) = ColoredJones.ofLink K N, Laurent in T = t^(1/4), at T = exp(2πi/(4N)); extended reals, log 0 = -∞; K is a smooth knot in S³; the volume is the real 2πL.
First proved or stated (we believe): Murakami, Murakami (2001), The colored Jones polynomials and the simplicial volume of a knot. -/
theorem generalVolumeConjecture
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ L : ℝ,
      Filter.limsup
          (fun N : ℕ =>
            ENNReal.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4))
                (Complex.exp_ne_zero _))
              (ColoredJones.ofLink K N)‖ₑ / N)
          Filter.atTop = L ∧
        ((2 * Real.pi * L : ℝ) : EReal) =
          ((Manifold3.jsjVolume ↥K.complement : ENNReal) : EReal) := sorry

end VolumeConjecture
