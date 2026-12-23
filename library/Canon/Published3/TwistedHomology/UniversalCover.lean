/-
Homology with local coefficients through a universal covering space.
-/
import Canon.AlgebraicTopology.LocalCoefficients.Homology
import Canon.Lemmas.Links3.TwistedHomology.Iso
import Canon.Lemmas.TwistedAlexander.CoveringChains

/-!
# Homology with local coefficients through a universal covering space

The homology of a space with local coefficients can be computed from the singular chains of any
simply connected covering space, with the action of the covering transformations.

## Main definition

* `Published3.universalCoverHomologyIso`: the isomorphism.
-/

universe u

open CategoryTheory AlgebraicTopology Published3.TwistedHomology

noncomputable section

namespace Published3

/-- Let `p : E → X` be a *universal covering*: `E` is simply connected, and `X` is the quotient of
`E` by a free and properly discontinuous action of a group `G`.  A point `e₀` of `E` gives the
isomorphism of `G` with `π₁(X, p(e₀))` that sends `g` to the class of the image of a path from
`g e₀` to `e₀`.  For a representation `A` of the fundamental group this is the *isomorphism from the
homology of the complex `S_*(E) ⊗_{k[G]} A`*, where `S_*(E)` is the singular chain complex of `E`,
*to the homology `H_n(X; A)` with local coefficients*.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.111.
See more: Friedl, Nagel, Orson and Powell, A survey of the foundations of four-manifold theory in the
topological category, arXiv:1910.07372, Definition A.2; Nicolaescu, Lectures on the Geometry of
Manifolds, Theorem 6.2.30; May and Shulman, Spectral sequences for local coefficients, Definition 11
Convention: G acts on S_*(E) on the left, the usual right action is x g = g⁻¹ x; in Mathlib's fundamental group the right factor of a product is run first; k is any commutative ring, a standard treatment has k = ℤ. -/
def universalCoverHomologyIso {k E G X : Type u} [CommRing k] [TopologicalSpace E]
    [TopologicalSpace X] [Group G] [MulAction G E] [ContinuousConstSMul G E]
    [SimplyConnectedSpace E] {p : E → X} (hp : IsQuotientCoveringMap p G) (e₀ : E)
    (A : Rep.{u} k (FundamentalGroup X (p e₀))) (n : ℕ) :
    (twistedChains (Rep.res (deckEquiv hp e₀).toMonoidHom A) (singularAction G E)).homology n ≅
      localCoefficientHomology k X (p e₀) A n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (twistedChainsMapIso (B := A) _
    (singularToLiftedSimplices hp e₀) (𝟙 _) (deckEquiv hp e₀).surjective
    (fun m => (singularEquivLiftedSimplex hp.isCoveringMap e₀ m).bijective) Function.bijective_id)

end Published3

end
