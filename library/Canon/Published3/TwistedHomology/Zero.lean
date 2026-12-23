/-
The homology with local coefficients in degree zero.
-/
import Canon.AlgebraicTopology.LocalCoefficients.Homology
import Canon.Lemmas.Links3.TwistedHomology.Zero

/-!
# Homology with local coefficients in degree zero

The homology of degree zero of a space with local coefficients is the module of coinvariants of the
fundamental group.

## Main definition

* `Published3.coinvariantsEquivHomologyZero`: the isomorphism between the two.
-/

universe u

open AlgebraicTopology Published3.TwistedHomology

noncomputable section

namespace Published3

/-- For a space `X` with fundamental group `π = π₁(X, x₀)` and a representation `A` of `π`, this is
the *isomorphism from the module of coinvariants `A_π` to the homology `H_0(X; A)`* with local
coefficients.  The module `A_π` is the quotient of `A` by the elements `g a - a`, and the class of
`a` goes to the class of `x̃₀ ⊗ a`, where `x̃₀` is the base point of the universal cover.  Only the
path component of `x₀` enters in the homology.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.120.
See more: Seong, A Torres formula for twisted Reidemeister torsion, arXiv:2412.00080, Definition 2.4,
Proposition 2.5; Sharifi, Abstract Algebra; Löh, Group Cohomology & Bounded Cohomology, Definition
2.2.7 -/
def coinvariantsEquivHomologyZero {k X : Type u} [CommRing k] [TopologicalSpace X] {x₀ : X}
    (A : Rep.{u} k (FundamentalGroup X x₀)) :
    A.ρ.Coinvariants ≃ₗ[k] localCoefficientHomology k X x₀ A 0 :=
  coinvariantsEquiv A (exists_edge_liftedBasePoint X x₀)

end Published3

end
