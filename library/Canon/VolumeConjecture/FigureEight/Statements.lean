/-
Statement of the generalized volume conjecture for the figure-eight knot.
-/
import Canon.ColoredJones.OfLink
import Canon.Knot.Sphere
import Canon.Knot.FigureEight
import Canon.Hyperbolic.FigureEightVolume
import Canon.NumberTheory.IrrationalityMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The generalized volume conjecture for the figure-eight knot: statement

For the figure-eight knot the generalized volume conjecture is a theorem.  With `k = N / a` for a
real number `a` near `1`, the values `J_N(exp (2πi/k))` of the coloured Jones polynomials grow at
the rate given by the volume function `Vol(M; u)`, `u = πi(a - 1)`, of the knot on its
A-polynomial curve.

The knot is a smooth knot `K` in the 3-sphere, the unit sphere of `ℝ⁴`, that is isotopic to the
image `Knot.figureEight.toSphere` of the figure-eight knot of `ℝ³`; its coloured Jones polynomial
`J_N` is `ColoredJones.ofLink K N`, a Laurent polynomial in the variable `q^{1/4}`.
The volume `Vol(M; u)` is `Hyperbolic.figureEightVolume` at `y = π|a - 1|`, the integral along
the A-polynomial curve of the knot that starts from the complete structure.

* `VolumeConjecture.generalizedVolumeConjecture_figureEight`: the theorem, for `a = 1` and for the
  irrational `a` near `1` with `log ‖N/a‖ / N → 0`, where `‖x‖` is the distance from `x` to the
  nearest integer; the irrational numbers of finite irrationality measure satisfy this condition.
-/

open scoped Manifold

namespace VolumeConjecture

/-- **Generalized volume conjecture for the figure-eight knot.** Let `K` be the figure-eight knot
in the 3-sphere, let `J_N(q)` be its coloured Jones polynomial for the `N`-dimensional
representation, with value `1` on the unknot, and write `‖x‖` for the distance from a real number
`x` to the nearest integer.
First, `log ‖N/a‖ / N → 0` for every irrational `a` of finite irrationality measure.  Second,
there is a neighbourhood `U` of `1` in the real line such that for every `a ∈ U` with `a = 1`, or
`a` irrational and `log ‖N/a‖ / N → 0`, the values `J_N(exp (2πi/k))` with `k = N / a` are nonzero
for all large `N`, and `2π/k · log |J_N(exp (2πi/k))|` tends, as `N → ∞`, to the value at
`y = π|a - 1|` of the volume function of the knot on its A-polynomial curve.

Catalogue: qt-ex-gukov-s-generalized-volume-conjecture-holds-for-the-figure-e
Convention: K is a smooth knot in S³, the unit sphere of ℝ⁴, isotopic to the figure-eight knot of ℝ³ ⊂ S³; J_N is ColoredJones.ofLink K N at T = exp(2πi/(4k)), T the fourth root of the source's variable; Vol(M; u) is Gukov's integral (5.25) at y = π|a - 1|, on the geometric branch of the A-polynomial curve.
First proved or stated (we believe): Murakami (2004), Some limits of the colored Jones polynomials of the figure-eight knot [case a=1: Kashaev and Ekholm]; Murakami (2016), Erratum to 'Some limits of the colored Jones polynomials of the figure-eight knot'; Gukov (2005), Three-dimensional quantum gravity, Chern-Simons theory, and the A-polynomial [identification of limit with volume function]. -/
theorem generalizedVolumeConjecture_figureEight
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    (∀ a : ℝ, Real.HasFiniteIrrationalityMeasure a →
        Filter.Tendsto (fun N : ℕ => Real.log |(N : ℝ) / a - round ((N : ℝ) / a)| / N)
          Filter.atTop (nhds 0)) ∧
      ∃ U ∈ nhds (1 : ℝ), ∀ a ∈ U,
        (a = 1 ∨
            (Irrational a ∧
              Filter.Tendsto (fun N : ℕ => Real.log |(N : ℝ) / a - round ((N : ℝ) / a)| / N)
                Filter.atTop (nhds 0))) →
          (∀ᶠ N : ℕ in Filter.atTop,
              LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                (Units.mk0
                  (Complex.exp (2 * Real.pi * Complex.I / (((N : ℝ) / a : ℝ) : ℂ) / 4))
                  (Complex.exp_ne_zero _))
                (ColoredJones.ofLink K N) ≠ 0) ∧
            Filter.Tendsto
              (fun N : ℕ =>
                2 * Real.pi / ((N : ℝ) / a) *
                  Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                    (Units.mk0
                      (Complex.exp (2 * Real.pi * Complex.I / (((N : ℝ) / a : ℝ) : ℂ) / 4))
                      (Complex.exp_ne_zero _))
                    (ColoredJones.ofLink K N)‖)
              Filter.atTop (nhds (Hyperbolic.figureEightVolume (Real.pi * |a - 1|))) := sorry

end VolumeConjecture
