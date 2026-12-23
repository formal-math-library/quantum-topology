import Canon.APolynomial
import Canon.ColoredJones.KnotFunction
import Canon.Knot.DoubleTwist
import Canon.Knot.PeripheralPair
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Knot.TwoBridge
import Canon.QHolonomic.MEssentialEquality
import Canon.QHolonomic.RecurrencePolynomial
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Nullstellensatz

/-!
# The AJ conjecture for two-bridge knots

Lê's theorem on the recurrence polynomial of a two-bridge knot `b(p, m)`: its degree in `L` is at
most `(p + 1) / 2`, its zero set at `t = -1` lies in the deformation variety up to lines
`M = c`, and the AJ conjecture holds when the A-polynomial is irreducible of `L`-degree
`(p - 1) / 2`; this covers the twist knots.  The statement is made in the quantum torus over
`ℂ[t, t⁻¹]`, for a knot of the 3-sphere.
-/

open scoped Manifold

namespace QHolonomic

open LaurentPolynomial in
/-- Let `K` be a knot in the 3-sphere.  Then `K` has a coloured Jones function
`J : ℤ → ℂ[t, t⁻¹]` (value `[n]` on the unknot, `J 0 = 0`, `J (-n) = -J n`), the annihilator
ideal of every such `J` in the quantum torus is not zero and `J` has a recurrence polynomial, `K`
has a meridian and longitude `(μ, ℓ)`, and it has an A-polynomial `(L - 1) * A₀`.
For all these, write `α` for any recurrence polynomial of `J` and `ε α` for its specialisation
at `t = -1`.

If `K` is the two-bridge knot `b(p, m)` with `p`, `m` odd and `0 < m < p`, then: the degree of `α`
in `L` is at most `(p + 1) / 2`; the zero set of `ε α` is `M`-essentially equal to an algebraic
subset of the zero set of `(L - 1) * A₀`; and if `A₀` is irreducible over `ℤ` and has degree
`(p - 1) / 2` in `L`, then `ε α` and `(L - 1) * A₀` differ by a nonzero rational function of `M`.

If `K` is a twist knot `K_k` or the mirror image of one, and is not the unknot, then `K` is such a
two-bridge knot `b(p, m)` whose `A₀` is irreducible of degree `(p - 1) / 2` in `L`, and `ε α` and
`(L - 1) * A₀` differ by a nonzero rational function of `M`.

Catalogue: qt-cor-aj-conjecture-for-twist-knots
Convention: the coloured Jones function is taken with complex coefficients, in the variable `t` of the source; the twist knots are the knots `K_k = J(2, 2k)` with `k` full twists, `k` any integer, and their mirror images `J(-2, -2k)`.
First proved or stated (we believe): Lê (2004), The colored Jones polynomial and the A-polynomial of knots. -/
theorem aj_twoBridge
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (t : ℂ[T;T⁻¹]ˣ) (ht : (t : ℂ[T;T⁻¹]) = T 1) :
    (∃ J : ℤ → ℂ[T;T⁻¹], ColoredJones.IsJonesFunction K J) ∧
    (∀ J : ℤ → ℂ[T;T⁻¹], ColoredJones.IsJonesFunction K J →
      (∃ P : Skein.QuantumTorus ℂ[T;T⁻¹] t Skein.detForm, P ≠ 0 ∧ P ∈ recurrenceIdeal t J) ∧
      ∃ α : Polynomial (Polynomial ℂ[T;T⁻¹]), IsRecurrencePolynomial t J α) ∧
    (∃ (x : K.complement) (μ ℓ : FundamentalGroup K.complement x),
      Knot.IsPeripheralPair K μ ℓ) ∧
    (∃ A₀ : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K ((MvPolynomial.X 0 - 1) * A₀)) ∧
    ∀ J : ℤ → ℂ[T;T⁻¹], ColoredJones.IsJonesFunction K J →
    ∀ α : Polynomial (Polynomial ℂ[T;T⁻¹]), IsRecurrencePolynomial t J α →
    ∀ A₀ : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K ((MvPolynomial.X 0 - 1) * A₀) →
    (∀ (p : ℕ) (b : ℤ), Odd p → Odd b → 0 < b → b < p → Knot.IsTwoBridge p b K →
      α.natDegree ≤ (p + 1) / 2 ∧
      (∃ I : Ideal (MvPolynomial (Fin 2) ℂ),
        MvPolynomial.zeroLocus ℂ I ⊆ MvPolynomial.zeroLocus ℂ
          (Ideal.span {MvPolynomial.map (Int.castRingHom ℂ) ((MvPolynomial.X 0 - 1) * A₀)}) ∧
        IsMEssentiallyEqualSet
          {v : Fin 2 → ℂ | Polynomial.evalEval (v 1) (v 0)
            (α.map (Polynomial.mapRingHom (eval₂ (RingHom.id ℂ) (-1)))) = 0}
          (MvPolynomial.zeroLocus ℂ I)) ∧
      (Irreducible A₀ → A₀.degreeOf 0 = (p - 1) / 2 →
        IsMEssentiallyEqual
          (α.map (Polynomial.mapRingHom (eval₂ (RingHom.id ℂ) (-1))))
          (MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X]
            ((MvPolynomial.X 0 - 1) * A₀)))) ∧
    (∀ k : ℤ, Knot.IsTwistKnot k K ∨ Knot.IsDoubleTwist (-2) (-(2 * k)) K →
      ¬ K.IsotopicB Knot.unknot.toSphere →
      (∃ (p : ℕ) (b : ℤ), Odd p ∧ Odd b ∧ 0 < b ∧ b < p ∧ Knot.IsTwoBridge p b K ∧
        Irreducible A₀ ∧ A₀.degreeOf 0 = (p - 1) / 2) ∧
      IsMEssentiallyEqual
        (α.map (Polynomial.mapRingHom (eval₂ (RingHom.id ℂ) (-1))))
        (MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X]
          ((MvPolynomial.X 0 - 1) * A₀))) :=
  sorry

end QHolonomic
