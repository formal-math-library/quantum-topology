/-
The homology of an aspherical space with local coefficients is the homology of its group.
-/
import Canon.AlgebraicTopology.LocalCoefficients.Homology
import Canon.Lemmas.Links3.TwistedHomology.Resolution

/-!
# Homology of aspherical spaces

The homology with local coefficients of a space with a contractible covering space is the homology
of its fundamental group.

## Main definition

* `Published3.asphericalHomologyIso`: the canonical isomorphism between the two.
-/

universe u

open CategoryTheory Published3.TwistedHomology

noncomputable section

namespace Published3

open Classical in
/-- Let `X` be an *aspherical* space: it has a covering `p : E → X` by a contractible space `E`, so
that the path component of `x₀ = p(e₀)` is an Eilenberg-MacLane space of type `K(π, 1)` for
`π = π₁(X, x₀)`.  For a representation `A` of `π` this is the *canonical isomorphism from the group
homology `H_n(π; A)` to the homology `H_n(X; A)` of `X` with local coefficients*.  The singular
chains of the universal cover form a projective resolution of the trivial representation, and the
isomorphism is induced by the comparison of the bar resolution of the group with this resolution.

See more: goldman-invariant-functions p.12
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.197.
See more: May and Shulman, Spectral sequences for local coefficients, Example 3
Convention: the covering need not reach the other path components of X, which do not enter into the homology. -/
def asphericalHomologyIso {k X E : Type u} [CommRing k] [TopologicalSpace X] [TopologicalSpace E]
    [ContractibleSpace E] {p : E → X} (cov : IsCoveringMap p) {e₀ : E} {x₀ : X} (he : p e₀ = x₀)
    (A : Rep.{u} k (FundamentalGroup X x₀)) (n : ℕ) :
    groupHomology A n ≅ AlgebraicTopology.localCoefficientHomology k X x₀ A n :=
  groupHomologyIso A n (universalCoverResolution cov he k)

end Published3

end
