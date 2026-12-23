import Canon.APolynomial
import Canon.AlgebraicSet.Zariski
import Canon.CharacterVariety.Abelian
import Canon.CharacterVariety.CharRing
import Canon.ColoredJones.KnotFunction
import Canon.Knot.DoubleTwist
import Canon.Knot.Hyperbolic
import Canon.Knot.PeripheralPair
import Canon.Knot.Pretzel
import Canon.Knot.Sphere
import Canon.Knot.TwoBridge
import Canon.QHolonomic.MEssentialEquality
import Canon.QHolonomic.RecurrencePolynomial
import Canon.Skein.LocalizedSkein
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# The Lê–Tran theorem on the AJ conjecture

A hyperbolic knot with exactly two irreducible components in its character variety, a reduced
universal character ring, a finitely generated localized skein module and a recurrence polynomial
of degree greater than one in `L` has the AJ property; the hyperbolic
`(-2, 3, 6n ± 1)`-pretzel knots and the hyperbolic two-bridge knots with two components in the
character variety satisfy these conditions.  The statement is made in the quantum torus over
`ℂ[t, t⁻¹]`, for a knot of the 3-sphere.
-/

open scoped Manifold

namespace QHolonomic

open LaurentPolynomial in
/-- Let `K` be a knot in the 3-sphere with knot group `π`.  Then `K` has a coloured Jones
function `J : ℤ → ℂ[t, t⁻¹]` (value `[n]` on the unknot, `J 0 = 0`, `J (-n) = -J n`), the
annihilator ideal of every such `J` in the quantum torus is not zero and `J` has a recurrence
polynomial, `K` has a meridian and longitude `(μ, ℓ)`, and it has an A-polynomial `A` (with its
factor `L - 1`).  For all these, let `α` be any recurrence polynomial of `J`.  The AJ
property of `K` is that `α` at `t = -1` and `A` differ by a nonzero rational function of `M`.
Consider the conditions:
(i) `K` is hyperbolic; (ii) the character variety of `π` has exactly two irreducible components,
one of them the set of abelian characters; (iii) `π` has a reduced universal character ring;
(iv) the complement of `K` has a finitely generated localized skein module; (v) the degree of `α`
in `L` is greater than `1`.

* If `K` satisfies (i)–(v), then `K` has the AJ property.
* If `K` is hyperbolic and is a `(-2, 3, 6n + 1)`- or `(-2, 3, 6n - 1)`-pretzel knot, or a
  two-bridge knot `b(p, m)` satisfying (ii), then `K` satisfies (ii)–(v) and has the AJ property.
* If `K` is hyperbolic and is a double twist knot `J(k, l)` with `k ≠ l`, or a two-bridge knot
  `b(p, 3)`, or a two-bridge knot `b(p, m)` with `p` prime and
  `gcd ((p - 1) / 2) ((m - 1) / 2) = 1`, then `K` is a two-bridge knot satisfying (ii).

Catalogue: qt-thm-le-tran-aj-for-pretzel-and-two-bridge-knots
Convention: the coloured Jones function is taken with complex coefficients, in the variable `t` of the source; in `b(p, m)` with `p` prime, `0 < m < p`.
First proved or stated (we believe): Lê, Tran (2015), On the AJ conjecture for knots. -/
theorem aj_leTran
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (t : ℂ[T;T⁻¹]ˣ) (ht : (t : ℂ[T;T⁻¹]) = T 1) :
    (∃ J : ℤ → ℂ[T;T⁻¹], ColoredJones.IsJonesFunction K J) ∧
    (∀ J : ℤ → ℂ[T;T⁻¹], ColoredJones.IsJonesFunction K J →
      (∃ P : Skein.QuantumTorus ℂ[T;T⁻¹] t Skein.detForm, P ≠ 0 ∧ P ∈ recurrenceIdeal t J) ∧
      ∃ α : Polynomial (Polynomial ℂ[T;T⁻¹]), IsRecurrencePolynomial t J α) ∧
    (∃ (x : K.complement) (μ ℓ : FundamentalGroup K.complement x),
      Knot.IsPeripheralPair K μ ℓ) ∧
    (∃ A : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K A) ∧
    ∀ J : ℤ → ℂ[T;T⁻¹], ColoredJones.IsJonesFunction K J →
    ∀ α : Polynomial (Polynomial ℂ[T;T⁻¹]), IsRecurrencePolynomial t J α →
    ∀ A : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K A →
    ∀ x : K.complement,
    (K.IsHyperbolic →
      (∃ C : Set (CharacterVariety.characterSet (FundamentalGroup K.complement x)),
        C ≠ CharacterVariety.abelianCharacters (FundamentalGroup K.complement x) ∧
        AlgebraicSet.irreducibleComponents
            (CharacterVariety.characterCoordinateRing (FundamentalGroup K.complement x)) =
          {CharacterVariety.abelianCharacters (FundamentalGroup K.complement x), C}) →
      IsReduced (CharacterVariety.CharRing ℂ (FundamentalGroup K.complement x)) →
      Skein.HasFiniteLocalizedSkeinModule K → 1 < α.natDegree →
      IsMEssentiallyEqual (α.map (Polynomial.mapRingHom (eval₂ (RingHom.id ℂ) (-1))))
        (MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X] A)) ∧
    (K.IsHyperbolic →
      ((∃ n : ℤ, Knot.IsPretzel [-2, 3, 6 * n + 1] K ∨ Knot.IsPretzel [-2, 3, 6 * n - 1] K) ∨
        (∃ (p : ℕ) (b : ℤ), Odd p ∧ Odd b ∧ IsCoprime (p : ℤ) b ∧ Knot.IsTwoBridge p b K) ∧
          ∃ C : Set (CharacterVariety.characterSet (FundamentalGroup K.complement x)),
            C ≠ CharacterVariety.abelianCharacters (FundamentalGroup K.complement x) ∧
            AlgebraicSet.irreducibleComponents
                (CharacterVariety.characterCoordinateRing (FundamentalGroup K.complement x)) =
              {CharacterVariety.abelianCharacters (FundamentalGroup K.complement x), C}) →
      (∃ C : Set (CharacterVariety.characterSet (FundamentalGroup K.complement x)),
        C ≠ CharacterVariety.abelianCharacters (FundamentalGroup K.complement x) ∧
        AlgebraicSet.irreducibleComponents
            (CharacterVariety.characterCoordinateRing (FundamentalGroup K.complement x)) =
          {CharacterVariety.abelianCharacters (FundamentalGroup K.complement x), C}) ∧
      IsReduced (CharacterVariety.CharRing ℂ (FundamentalGroup K.complement x)) ∧
      Skein.HasFiniteLocalizedSkeinModule K ∧ 1 < α.natDegree ∧
      IsMEssentiallyEqual (α.map (Polynomial.mapRingHom (eval₂ (RingHom.id ℂ) (-1))))
        (MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X] A)) ∧
    (K.IsHyperbolic →
      ((∃ k l : ℤ, k ≠ l ∧ Knot.IsDoubleTwist k l K) ∨
        (∃ p : ℕ, Odd p ∧ Nat.Coprime p 3 ∧ Knot.IsTwoBridge p 3 K) ∨
        ∃ (p : ℕ) (b : ℤ), p.Prime ∧ Odd p ∧ Odd b ∧ 0 < b ∧ b < p ∧
          Int.gcd (((p : ℤ) - 1) / 2) ((b - 1) / 2) = 1 ∧ Knot.IsTwoBridge p b K) →
      (∃ (p : ℕ) (b : ℤ), Odd p ∧ Odd b ∧ IsCoprime (p : ℤ) b ∧ Knot.IsTwoBridge p b K) ∧
        ∃ C : Set (CharacterVariety.characterSet (FundamentalGroup K.complement x)),
          C ≠ CharacterVariety.abelianCharacters (FundamentalGroup K.complement x) ∧
          AlgebraicSet.irreducibleComponents
              (CharacterVariety.characterCoordinateRing (FundamentalGroup K.complement x)) =
            {CharacterVariety.abelianCharacters (FundamentalGroup K.complement x), C}) :=
  sorry

end QHolonomic
