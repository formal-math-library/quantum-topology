/-
Statements of the theorems of Friedl and Vidussi relating twisted Alexander polynomials and
fibrations of 3-manifolds over the circle.
-/
import Canon.Manifold3.FibersOverCircle
import Canon.Manifold3.BoundaryTori
import Canon.Manifold3.ThurstonNormOfHom
import Canon.AlgebraicTopology.BettiNumber
import Canon.Manifold.Orientation
import Canon.TwistedAlexander.Basic
import Canon.TwistedAlexander.Divisibility
import Canon.Algebra.LaurentBreadth
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Circle

/-!
# Twisted Alexander polynomials and fibred 3-manifolds: statements

Let `N` be a compact, connected, oriented 3-manifold whose boundary is empty or a union of tori,
and let `φ : π₁(N) → ℤ` be a non-trivial homomorphism, that is, a non-zero class in `H¹(N; ℤ)`.
For a surjection `α` of `π₁(N)` onto a finite group `G`, consider the condition

* the twisted Alexander polynomial of `(N, φ, α)`, that is, the first twisted Alexander
  polynomial for the representation of `π₁(N)` on `ℤ[G]` by left multiplication through `α`, is
  monic, and its breadth is `|G| ‖φ‖_T + (1 + b₃(N)) div φ_α`,

where `‖φ‖_T` is the Thurston norm, `b₃` the third Betti number and `div φ_α` the divisibility of
the restriction of `φ` to the kernel of `α`.

* `TwistedAlexanderB.fibersOverCircle_of_isMonic_of_breadth`: if the condition holds for every
  `α`, then `(N, φ)` fibers over the circle.
* `TwistedAlexanderB.isMonic_and_breadth_of_fibersOverCircle`: if `(N, φ)` fibers over the circle
  and `N` is neither `S¹ × S²` nor `S¹ × D²`, then the condition holds for every `α`.

A 3-manifold is a type with Mathlib's structure of a smooth manifold modelled on the closed
half-space `EuclideanHalfSpace 3`. That its boundary is empty or a union of tori is the hypothesis
`Nonempty (Manifold3.BoundaryTori N k)` for some `k`: the boundary is the disjoint union of `k`
embedded tori `Circle × Circle`, and it is empty when `k = 0`.

## The homomorphisms `α`

Both theorems are stated for surjective `α`, as Theorem 6.3 of the survey of Friedl and Vidussi
is; Theorems 1.1 and 1.2 of their paper are printed for any homomorphism to a finite group. If
the image of `α` has index `k` in `G`, then `ℤ[G]` is the direct sum of `k` copies of the group
ring of the image as a module over `π₁(N)`, so the polynomial of `α` is the `k`-th power of the
polynomial of `α` regarded as a surjection onto its image, and its breadth is
`|G| ‖φ‖_T + k (1 + b₃(N)) div φ_α` whenever the second theorem applies. For `k > 1` this is not
the value in the condition, so the condition is stated here for surjections; stated with this value for all homomorphisms it
would fail for every `(N, φ)`, already at the trivial homomorphism to a group of order two.

The Thurston norm has values in `ℕ∞` and the breadth of the zero polynomial is `⊥`, so the degree
equation is an equation in `WithBot ℕ∞`.
-/

open scoped Manifold ContDiff

namespace TwistedAlexanderB

/-- **Twisted Alexander polynomials detect fibred 3-manifolds** (Friedl–Vidussi).  Let `N` be a
compact, connected, oriented 3-manifold whose boundary is the union of `k` tori (it is empty when
`k = 0`), with base point `x₀`, and let `φ : π₁(N, x₀) → ℤ` be a non-trivial homomorphism.  Suppose
that for every finite group `G` and every surjective homomorphism `α : π₁(N, x₀) → G` the twisted
Alexander polynomial of `(N, φ, α)`, for the action of `π₁(N)` on `ℤ[G]` through `α`, has a
representative `Δ` that is monic and whose breadth (highest minus lowest exponent) is
`|G| ‖φ‖_T + (1 + b₃(N)) div φ_α`.  Then `(N, φ)` fibers over the circle.

Catalogue: qt-thm-twisted-alexander-polynomials-detect-fibered-3-manifolds
Convention: α ranges over surjections, as in the survey's Theorem 6.3; over all homomorphisms the hypothesis never holds: the trivial α into a group of order 2 gives the square of the untwisted polynomial, and the stated degree is not doubled; one representative is monic of the stated breadth.
First proved or stated (we believe): Friedl–Vidussi (2011), Twisted Alexander polynomials detect fibered 3-manifolds. -/
theorem fibersOverCircle_of_isMonic_of_breadth
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N)
    {k : ℕ} (hbd : Nonempty (Manifold3.BoundaryTori N k))
    (x₀ : N) (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (hφ : φ ≠ 1)
    (h : ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G),
      Function.Surjective α →
      ∃ Δ : LaurentPolynomial ℤ,
        IsTwistedAlexanderPolynomial φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧ Δ.IsMonic ∧
        WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
          ((Nat.card G * Manifold3.thurstonNormOfHom φ +
            ((1 + (AlgebraicTopology.bettiNumber 3 N).toNat) *
              (φ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    Manifold3.FibersOverCircle φ := sorry

/-- **Fibred classes have monic twisted Alexander polynomials of the expected degree**
(Friedl–Vidussi, after Cha, Kitano–Morifuji, Goda–Kitano–Morifuji, Friedl–Kim).  Let `N` be a
compact, connected, oriented 3-manifold whose boundary is the union of `k` tori (it is empty when
`k = 0`), homeomorphic neither to `S¹ × S²` nor to `S¹ × D²`, with base point `x₀`, and let
`φ : π₁(N, x₀) → ℤ` be a non-trivial homomorphism such that `(N, φ)` fibers over the circle.  Then
for every finite group `G` and every surjective homomorphism `α : π₁(N, x₀) → G` the twisted
Alexander polynomial of `(N, φ, α)`, for the action of `π₁(N)` on `ℤ[G]` through `α`, has a
representative `Δ` that is monic and whose breadth (highest minus lowest exponent) is
`|G| ‖φ‖_T + (1 + b₃(N)) div φ_α`.

Catalogue: qt-thm-fibered-class-has-monic-twisted-alexander-polynomials
Convention: α is onto: if its image has index k > 1, the group ring of G is k copies of that of the image, the polynomial is a k-th power and the degree stated here fails; one representative of the polynomial is monic of the stated breadth; S² is the unit sphere of ℝ³, D² the closed unit disc of ℂ.
First proved or stated (we believe): Friedl–Kim (2006), The Thurston norm, fibered manifolds and twisted Alexander polynomials. -/
theorem isMonic_and_breadth_of_fibersOverCircle
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N)
    {k : ℕ} (hbd : Nonempty (Manifold3.BoundaryTori N k))
    (hS2 : ¬ Nonempty (N ≃ₜ Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hD2 : ¬ Nonempty (N ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1))
    (x₀ : N) (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (hφ : φ ≠ 1)
    (hfib : Manifold3.FibersOverCircle φ)
    (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G)
    (hα : Function.Surjective α) :
    ∃ Δ : LaurentPolynomial ℤ,
      IsTwistedAlexanderPolynomial φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧ Δ.IsMonic ∧
      WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
        ((Nat.card G * Manifold3.thurstonNormOfHom φ +
          ((1 + (AlgebraicTopology.bettiNumber 3 N).toNat) *
            (φ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) : WithBot ℕ∞) := sorry

end TwistedAlexanderB
