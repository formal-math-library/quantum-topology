import Canon.APolynomial
import Canon.ColoredJones.KnotFunction
import Canon.Knot.FigureEight
import Canon.Knot.PeripheralPair
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.QHolonomic.CharacteristicVariety
import Canon.QHolonomic.EssentialEquality
import Canon.QHolonomic.IntegralRecurrencePolynomial
import Canon.QHolonomic.MEssentialEquality

/-!
# The AJ conjecture for the trefoil and the figure-eight knot

Garoufalidis checked his two conjectures on the trefoil knots and on the figure-eight knot: the
recurrence polynomial of the coloured Jones function, specialised at `t = -1`, is the
A-polynomial up to a factor in `M`, and the closure of the characteristic variety is essentially
equal to that of the deformation variety.  The statement is made in the quantum torus over
`ℂ[t, t⁻¹]`, for a knot of the 3-sphere.
-/

open scoped Manifold

namespace QHolonomic

open LaurentPolynomial in
/-- Let `K` be a knot in the 3-sphere that is a figure-eight knot or a trefoil knot of either
chirality.  Then `K` has a coloured Jones function `J : ℤ → ℂ[t, t⁻¹]` (`J n` is the coloured
Jones polynomial of colour `n ≥ 1` with value `[n]` on the unknot, `J 0 = 0` and
`J (-n) = -J n`), the annihilator ideal of every such `J` in the quantum torus is not zero and
`J` has a recurrence polynomial (coefficients in `ℤ[t, t⁻¹][M]` without a common divisor), `K` has
a meridian and longitude `(μ, ℓ)`, and `K` has an A-polynomial (the factor `L - 1` kept).  For all
these:
every recurrence polynomial `α` of `J`, specialised at `t = -1`, differs from every A-polynomial
`A` of `K` by a nonzero rational function of `M`; and the Zariski closure in `ℂ²` of the
characteristic variety of the recurrence ideal of `J` is essentially equal to the Zariski closure
in `ℂ²` of the deformation variety of `K`.

Catalogue: qt-prop-aj-conjecture-for-the-trefoil-and-figure-eight
Convention: complex coefficients, and the variable `t` for which the unknot has `(t ^ (2 * n) - t ^ (-2 * n)) / (t ^ 2 - t ^ (-2))`.
First proved or stated (we believe): Garoufalidis (2004), On the characteristic and deformation varieties of a knot. -/
theorem aj_trefoil_figureEight
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h₀ : K.IsotopicB Knot.figureEight.toSphere ∨ K.IsotopicB Knot.leftTrefoil.toSphere ∨
      K.IsotopicB Knot.rightTrefoil.toSphere)
    (t : ℂ[T;T⁻¹]ˣ) (ht : (t : ℂ[T;T⁻¹]) = T 1) :
    (∃ J : ℤ → ℂ[T;T⁻¹], ColoredJones.IsJonesFunction K J) ∧
    (∀ J : ℤ → ℂ[T;T⁻¹], ColoredJones.IsJonesFunction K J →
      (∃ P : Skein.QuantumTorus ℂ[T;T⁻¹] t Skein.detForm, P ≠ 0 ∧ P ∈ recurrenceIdeal t J) ∧
      ∃ α : Polynomial (Polynomial ℤ[T;T⁻¹]), IsIntegralRecurrencePolynomial t J α) ∧
    (∃ (x : K.complement) (μ ℓ : FundamentalGroup K.complement x),
      Knot.IsPeripheralPair K μ ℓ) ∧
    (∃ A : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K A) ∧
    ∀ J : ℤ → ℂ[T;T⁻¹], ColoredJones.IsJonesFunction K J →
      (∀ α : Polynomial (Polynomial ℤ[T;T⁻¹]), IsIntegralRecurrencePolynomial t J α →
        ∀ A : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K A →
          IsMEssentiallyEqual
            (α.map (Polynomial.mapRingHom (eval₂ (Int.castRingHom ℂ) (-1))))
            (MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X] A)) ∧
      IsEssentiallyEqual
        (MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ
          (characteristicVariety (eval₂ (RingHom.id ℂ) (-1)) t (by simp [ht])
            (recurrenceIdeal t J))))
        (MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (Knot.deformationVariety K))) :=
  sorry

end QHolonomic
