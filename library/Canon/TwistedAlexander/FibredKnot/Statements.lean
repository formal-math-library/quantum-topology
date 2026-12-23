/-
Statement of the criterion of Friedl and Vidussi for fibred knots.
-/
import Canon.Knot.Fibred
import Canon.Knot.Tube
import Canon.TwistedAlexander.Basic
import Canon.TwistedAlexander.Divisibility
import Canon.Algebra.LaurentBreadth
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Twisted Alexander polynomials detect fibred knots: statement

A knot `K` in the 3-sphere is fibred exactly when all the twisted Alexander polynomials of its
exterior that come from surjections of the knot group onto finite groups are monic of the
expected degree.

The 3-sphere is the unit sphere of `EuclideanSpace ℝ (Fin 4)`.  The exterior of `K` is taken with
respect to a tubular neighbourhood `T : Knot.Tube K`, and the statement holds for every such `T`.
The knot group is the fundamental group of the exterior at a base point `x₀`.
-/

open scoped Manifold

namespace TwistedAlexanderB

/-- **Friedl–Vidussi criterion for fibred knots.**  Let `K` be a knot in the 3-sphere, `T` a
tubular neighbourhood of `K` and `X = T.exterior` the knot exterior, with base point `x₀`.  Let
`φ : π₁(X, x₀) → ℤ` be a generator of the group `Hom(π₁(X), ℤ) = H¹(X; ℤ)`.  Then `K` is fibred if
and only if the following holds for every finite group `G` and every surjective homomorphism
`α : π₁(X, x₀) → G`: the twisted Alexander polynomial of `(X, φ, α)`, for the action of
`π₁(X)` on `ℤ[G]` through `α`, has a representative `Δ` that is monic and whose breadth (highest
minus lowest exponent) is `|G| (2 g(K) - 1) + div φ_α`, where `g(K)` is the genus of `K` and
`div φ_α` is the divisibility of the restriction of `φ` to the kernel of `α`.

Catalogue: qt-cor-twisted-alexander-polynomials-detect-fibred-knots
Convention: the polynomial is defined up to units, so the statement asks for one representative that is monic with the stated breadth; the degree equation is one between integers, 2 g(K) - 1 being negative for the unknot; the exterior is taken for an arbitrary tubular neighbourhood.
First proved or stated (we believe): Friedl, Kim (2006), The Thurston norm, fibered manifolds and twisted Alexander polynomials [fibred implies monic and degree condition]; Cha (2003), Fibred knots and twisted Alexander invariants [earlier monic result for certain quotients]; Friedl, Vidussi (2011), Twisted Alexander polynomials detect fibered 3-manifolds [converse]. -/
theorem isFibred_iff_isMonic_and_breadth
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (x₀ : T.exterior) (φ : FundamentalGroup T.exterior x₀ →* Multiplicative ℤ)
    (hφ : Subgroup.zpowers φ = ⊤) :
    Knot.IsFibred K ↔
      ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup T.exterior x₀ →* G),
        Function.Surjective α →
        ∃ Δ : LaurentPolynomial ℤ,
          IsTwistedAlexanderPolynomial φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧
          Δ.IsMonic ∧
          WithBot.map (Nat.cast : ℕ → ℤ) Δ.breadth =
            ((Nat.card G * (2 * Knot.genus K - 1) + (φ.comp α.ker.subtype).divisibility : ℤ) :
              WithBot ℤ) := sorry

end TwistedAlexanderB
