import Canon.APolynomial
import Canon.ColoredJones.KnotFunction
import Canon.Knot.Hyperbolic
import Canon.Knot.PeripheralPair
import Canon.Knot.Sphere
import Canon.QHolonomic.RecurrencePolynomial
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# The AJ conjecture

Garoufalidis' conjecture that the recurrence polynomial of the coloured Jones function of a knot,
specialised at `q = 1`, has the same factors as the A-polynomial of the knot.  It is stated in the
quantum torus over `ℚ[q ^ (1 / 2), q ^ (-1 / 2)]`, in which `L * M = q * M * L`, for a hyperbolic
knot of the 3-sphere.
-/

open scoped Manifold

namespace QHolonomic

open LaurentPolynomial in
/-- The AJ conjecture.  Let `K` be a hyperbolic knot in the 3-sphere.  Its coloured Jones
polynomials are Laurent polynomials in `q ^ (1 / 2) = t ^ 2`: there is a function
`J : ℤ → ℚ[q ^ (1 / 2), q ^ (-1 / 2)]` such that `n ↦ J n (t ^ 2)` is the coloured Jones function
of `K` in the variable `t` (value `[n]` on the unknot, `J 0 = 0`, `J (-n) = -J n`), the
annihilator ideal of every such `J` in the quantum torus is not zero, and `J` has a recurrence
polynomial.  The knot has a meridian and longitude `(μ, ℓ)`, and it has an A-polynomial
`(L - 1) * A₀`.  The conjecture is that for all these, `A₀ (L, M)` is `B (L, M ^ 2)`
for a polynomial `B`, and for every recurrence polynomial `α` of `J` its specialisation `ε α` at
`q ^ (1 / 2) = 1` and `(L - 1) * B` have the same squarefree part up to a nonzero factor in `ℚ(M)`:
the same polynomials in `L` that are irreducible over `ℚ(M)` divide both.

Garoufalidis states the conjecture for every knot, and as an equality of the two sides up to a
factor in `ℚ(M)`.  This theorem claims less, in two ways.  It does not compare multiplicities: with
them the conjecture, as we formalise it, fails in Lean for the square knot, as `ConjectureProofs.AJ.not_aj_conjecture` proves.
And it is restricted to hyperbolic knots: among the others, counterexamples to the comparison
without multiplicities have been announced, for Whitehead doubles of torus knots.

Catalogue: qt-thm-newst-109
Convention: the Laurent variable is `q ^ (1 / 2)`, where the left-handed trefoil has Jones polynomial `q + q ^ 3 - q ^ 4`; it is the square of the variable `t` of the coloured Jones function of a knot. Multiplicities are left out: for the square knot `ε α` has the factor `(L - 1) ^ 2`.
First proved or stated (we believe): Garoufalidis (2004), On the characteristic and deformation varieties of a knot; Gukov (2005), Three-dimensional quantum gravity, Chern-Simons theory, and the A-polynomial [independently, in a related physical form]; Lê (2004), The colored Jones polynomial and the A-polynomial of knots [without multiplicities]. -/
theorem aj_conjecture
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsHyperbolic)
    (t : ℚ[T;T⁻¹]ˣ) (ht : (t : ℚ[T;T⁻¹]) = T 1) :
    (∃ J : ℤ → ℚ[T;T⁻¹],
      ColoredJones.IsJonesFunction K (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n))) ∧
    (∀ J : ℤ → ℚ[T;T⁻¹],
      ColoredJones.IsJonesFunction K (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
      (∃ P : Skein.QuantumTorus ℚ[T;T⁻¹] t Skein.detForm, P ≠ 0 ∧ P ∈ recurrenceIdeal t J) ∧
      ∃ α : Polynomial (Polynomial ℚ[T;T⁻¹]), IsRecurrencePolynomial t J α) ∧
    (∃ (x : K.complement) (μ ℓ : FundamentalGroup K.complement x),
      Knot.IsPeripheralPair K μ ℓ) ∧
    (∃ A₀ : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K ((MvPolynomial.X 0 - 1) * A₀)) ∧
    ∀ J : ℤ → ℚ[T;T⁻¹],
      ColoredJones.IsJonesFunction K (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
      ∀ α : Polynomial (Polynomial ℚ[T;T⁻¹]), IsRecurrencePolynomial t J α →
        ∀ A₀ : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K ((MvPolynomial.X 0 - 1) * A₀) →
          ∃ B : Polynomial (Polynomial ℚ),
            B.map (Polynomial.expand ℚ 2 : Polynomial ℚ →+* Polynomial ℚ) =
                MvPolynomial.aeval
                  ![(Polynomial.X : Polynomial (Polynomial ℚ)), Polynomial.C Polynomial.X] A₀ ∧
              ∀ P : Polynomial (RatFunc ℚ), Irreducible P →
                (P ∣ (α.map (Polynomial.mapRingHom (eval₂ (RingHom.id ℚ) 1))).map
                    (algebraMap (Polynomial ℚ) (RatFunc ℚ)) ↔
                  P ∣ ((Polynomial.X - 1) * B).map (algebraMap (Polynomial ℚ) (RatFunc ℚ))) :=
  sorry

end QHolonomic
