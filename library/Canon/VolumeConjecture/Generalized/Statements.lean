/-
Statement of the generalized volume conjecture.
-/
import Canon.ColoredJones.OfLink
import Canon.Knot.Hyperbolic
import Canon.Hyperbolic.ConeVolume
import Canon.NumberTheory.IrrationalityMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The generalized volume conjecture: statement

Gukov's generalized volume conjecture, in the form given by Costantino, deforms the point at which
the coloured Jones polynomials of a hyperbolic knot are evaluated, from `exp (2πi/n)` to
`exp (2πi(1 + a)/n)`, and predicts that their growth is governed by the volume `Vol_a` of the
hyperbolic structure on the knot complement whose meridian holonomy has eigenvalues `exp (±πia)`:
the cone structure of cone angle `2π|a|` along the knot, and the complete structure for `a = 0`.

A knot is a smooth knot `K` in the 3-sphere, the unit sphere of `ℝ⁴`.  Its coloured Jones
polynomial `J'_n` is `ColoredJones.ofLink K n`, a Laurent polynomial in the variable `q^{1/4}`.
The volume `Vol_a` is `Hyperbolic.deformedVolume`.

* `VolumeConjecture.generalizedVolumeConjecture`: the conjecture, for `a = 0` and for the
  irrational `a` of finite irrationality measure in a neighbourhood of `0`.
-/

open scoped Manifold

namespace VolumeConjecture

/-- **Generalized volume conjecture.** Let `K` be a hyperbolic knot in the 3-sphere and let
`J'_n(q)` be its coloured Jones polynomial for the `n`-dimensional representation, with value `1`
on the unknot.  There is a neighbourhood `U` of `0` in the real line such that for every `a ∈ U`
that is `0` or irrational of finite irrationality measure,
`2π(1 + a)/n · log |J'_n(exp (2πi(1 + a)/n))|` tends, as `n → ∞`, to the volume `Vol_a(K)` of the
hyperbolic structure on the complement of `K` whose meridian holonomy has eigenvalues
`exp (±πia)`.  In detail: for such `a` the volume `Vol_a(K)` is finite, the values
`J'_n(exp (2πi(1 + a)/n))` are nonzero for all large `n`, and the sequence converges to
`Vol_a(K)`.

Catalogue: qt-thm-generalized-volume-conjecture-gukov
Convention: K is a smooth knot in S³, the unit sphere of ℝ⁴; J'_n is ColoredJones.ofLink K n, a Laurent polynomial in the fourth root T of the source's variable, taken at T = exp(2πi(1+a)/(4n)); its values are nonzero for large n; Vol_a is finite and then read as a real number.
First proved or stated (we believe): Gukov (2005), Three-dimensional quantum gravity, Chern-Simons theory, and the A-polynomial. -/
theorem generalizedVolumeConjecture
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsHyperbolic) :
    ∃ U ∈ nhds (0 : ℝ), ∀ a ∈ U, a = 0 ∨ Real.HasFiniteIrrationalityMeasure a →
      Hyperbolic.deformedVolume K.carrier a ≠ ⊤ ∧
        (∀ᶠ n : ℕ in Filter.atTop,
            LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (1 + a) / n / 4))
                (Complex.exp_ne_zero _))
              (ColoredJones.ofLink K n) ≠ 0) ∧
          Filter.Tendsto
            (fun n : ℕ =>
              2 * Real.pi * (1 + a) / n *
                Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                  (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (1 + a) / n / 4))
                    (Complex.exp_ne_zero _))
                  (ColoredJones.ofLink K n)‖)
            Filter.atTop
            (nhds (Hyperbolic.deformedVolume K.carrier a).toReal) := sorry

end VolumeConjecture
