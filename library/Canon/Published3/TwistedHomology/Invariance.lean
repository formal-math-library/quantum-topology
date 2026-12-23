/-
Homology with local coefficients: base points and homeomorphisms.
-/
import Canon.AlgebraicTopology.LocalCoefficients.Homology
import Canon.Lemmas.Links3.TwistedHomology.Iso
import Canon.Lemmas.Links3.TwistedHomology.Lifted
import Canon.Lemmas.TwistedAlexander.LiftedFunctoriality

/-!
# Invariance of homology with local coefficients

The homology of a space with local coefficients does not depend on the base point, and
homeomorphisms preserve it.

## Main definitions

* `Published3.basePointHomologyIso`: the isomorphism for a path between two base points.
* `Published3.homeomorphHomologyIso`: the isomorphism for a homeomorphism.
-/

universe u

open CategoryTheory AlgebraicTopology Published3.TwistedHomology

noncomputable section

namespace Published3

variable {k X Y : Type u} [CommRing k] [TopologicalSpace X] [TopologicalSpace Y]

/-- The *change of base point* for homology with local coefficients.  A path `γ` from `x₀` to `x₁`
gives an isomorphism from `π₁(X, x₀)` to `π₁(X, x₁)`, and a representation `A` of `π₁(X, x₁)`
becomes a representation `γ^*A` of `π₁(X, x₀)`.  This is the isomorphism from `H_n(X, x₀; γ^*A)` to
`H_n(X, x₁; A)` that sends the class of a cycle to the class of the cycle in which a simplex of the
universal cover, given by a singular simplex and a class `c` of paths from `x₀` to its vertex `0`,
is replaced by the same singular simplex with the class `γ⁻¹ c`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.117.
See more: Friedl and Kim, The Thurston norm, fibered manifolds and twisted Alexander polynomials,
arXiv:math/0505594, §2.1, Lemma 2.1; May and Shulman, Spectral sequences for local coefficients,
Definition 11
See more: friedl-vidussi-twisted-alexander-fibered p.7 -/
def basePointHomologyIso {x₀ x₁ : X} (γ : Path x₀ x₁) (A : Rep.{u} k (FundamentalGroup X x₁))
    (n : ℕ) :
    localCoefficientHomology k X x₀
        (Rep.res (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom A) n ≅
      localCoefficientHomology k X x₁ A n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (twistedChainsMapIso (B := A) _
    (liftedSimplicesBasePointChange γ) (𝟙 _)
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).surjective
    (bijective_appRes_liftedSimplicesBasePointChange γ) Function.bijective_id)

/-- The invariance of homology with local coefficients under *homeomorphisms*.  For a homeomorphism
`h : X → Y`, a representation `A` of `π₁(Y, h(x₀))` becomes a representation `h^*A` of `π₁(X, x₀)`.
This is the isomorphism from `H_n(X; h^*A)` to `H_n(Y; A)` that is induced by `h`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.118.
See more: Kwasik and Sun, Local Coefficients Revisited, arXiv:1801.01148, §3, Theorem 1
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.119.
See more: Kwasik and Sun, Local Coefficients Revisited, arXiv:1801.01148, §3, Theorem 1 -/
def homeomorphHomologyIso (h : X ≃ₜ Y) (x₀ : X) (A : Rep.{u} k (FundamentalGroup Y (h x₀)))
    (n : ℕ) :
    localCoefficientHomology k X x₀ (Rep.res (FundamentalGroup.map (h : C(X, Y)) x₀) A) n ≅
      localCoefficientHomology k Y (h x₀) A n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (twistedChainsMapIso (B := A) _
    (liftedSimplicesMap (h : C(X, Y)) x₀) (𝟙 _)
    (bijective_fundamentalGroup_map_homeomorph h x₀).surjective
    (LiftedSimplex.bijective_push_homeomorph h x₀) Function.bijective_id)

end Published3

end
