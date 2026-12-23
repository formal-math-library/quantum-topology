/-
Chains with twisted coefficients of a covering space.
-/
import Canon.Lemmas.Links3.TwistedHomology.CosetMap
import Canon.Lemmas.Links3.TwistedHomology.Lifted

/-!
# Chains with twisted coefficients of a covering space

Let `q : Y → X` be a covering map.  The universal cover of `Y` is the universal cover of `X`, and
the fundamental group of `Y` acts on it as a subgroup of the fundamental group of `X`.  This
compares the homology of `Y` and of `X` with twisted coefficients.

## Main definitions

* `Published3.coveringTwistedChainsIso`: the twisted chains of the universal cover of `Y` for a
  subgroup `T` of `π₁(Y)` are those of the universal cover of `X` for the image of `T` in `π₁(X)`.
* `Published3.coveringCosetChainsIso`: the chains of `Y` with coefficients in `R[π₁(Y)/H][t^{±1}]`
  are the chains of `X` with coefficients in `R[π₁(X)/q_*H][t^{±1}]`.
* `Published3.coveringCosetModuleEquiv`: the resulting formula for twisted Alexander modules.
-/

universe u

open CategoryTheory Opposite Simplicial AlgebraicTopology Published3.TwistedHomology
open scoped LaurentPolynomial

noncomputable section

namespace Published3

/-- Let `q : Y → X` be a covering map, `y₀` a point of `Y` and `T` a subgroup of `π₁(Y, y₀)`, with
image `q_*(T)` in `π₁(X, q(y₀))`, and let `A` be a representation of `q_*(T)`.  This is the
*isomorphism from the chains of the universal cover of `Y` twisted by `A` for the action of `T` to
the chains of the universal cover of `X` twisted by `A` for the action of `q_*(T)`*.  A singular
simplex of the universal cover of `Y` is a pair of a singular simplex `σ` of `Y` and a class `c` of
paths from `y₀` to its vertex `0`, and the class of `(σ, c) ⊗ a` goes to the class of
`(q ∘ σ, q ∘ c) ⊗ a`.

See more: standard textbooks -/
def coveringTwistedChainsIso {k X Y : Type u} [CommRing k] [TopologicalSpace X]
    [TopologicalSpace Y] {q : Y → X} (cov : IsCoveringMap q) (y₀ : Y)
    (T : Subgroup (FundamentalGroup Y y₀))
    (A : Rep.{u} k (T.map (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀))) :
    twistedChains (Rep.res ((FundamentalGroup.map ⟨q, cov.continuous⟩ y₀).subgroupMap T) A)
        (liftedSimplicesAction Y y₀ ⋙ Action.res (Type u) T.subtype) ≅
      twistedChains A (liftedSimplicesAction X (q y₀) ⋙
        Action.res (Type u) (T.map (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀)).subtype) :=
  haveI := isIso_twistedChainsMap
    (θ := subgroupSimplicialMap _ T (liftedSimplicesMap ⟨q, cov.continuous⟩ y₀))
    (φ := 𝟙 (Rep.res ((FundamentalGroup.map ⟨q, cov.continuous⟩ y₀).subgroupMap T) A))
    (MonoidHom.subgroupMap_surjective _ T)
    (fun _ => ⟨liftedSimplexMap_injective cov y₀, liftedSimplexMap_surjective cov y₀⟩)
    Function.bijective_id
  asIso (twistedChainsMap _
    (subgroupSimplicialMap _ T (liftedSimplicesMap ⟨q, cov.continuous⟩ y₀)) (𝟙 _))

section Coset

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q : Y → X}
  (cov : IsCoveringMap q) (y₀ : Y) (H : Subgroup (FundamentalGroup Y y₀))
  (φ : FundamentalGroup X (q y₀) →* Multiplicative ℤ) (R : Type) [CommRing R]

/-- The **covering formula** for chains with coefficients in the cosets of a subgroup.  Let
`q : Y → X` be a covering map, `H` a subgroup of `π₁(Y, y₀)`, `φ` a homomorphism from `π₁(X, q(y₀))`
to the integers and `R` a commutative ring.  This is the isomorphism from the chains of `Y` with
coefficients in `R[π₁(Y)/H][t^{±1}]`, twisted by the pullback of `φ` to `Y`, to the chains of `X`
with coefficients in `R[π₁(X)/q_*(H)][t^{±1}]`, twisted by `φ`.  It is induced by `q`: the class of
`(σ, c) ⊗ (p ⊗ g H)`, for a simplex `(σ, c)` of the universal cover of `Y`, goes to the class of
`(q ∘ σ, q ∘ c) ⊗ (p ⊗ q_*(g) q_*(H))`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.113.
See more: Hillman, Livingston and Naik, Twisted Alexander polynomials of periodic knots,
arXiv:math/0412380, §2, Theorem 6 (Shapiro's Lemma)
Convention: an element g of Mathlib's fundamental group, in whose products the right factor is run first, acts on the coefficients by p ⊗ c ↦ t^φ(g) p ⊗ g c; a cohomology class that is evaluated on loops enters as φ⁻¹; φ, H and R are arbitrary. -/
def coveringCosetChainsIso :
    twistedChains
        (cosetCoefficients H (φ.comp (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀)) R)
        (liftedSimplicesAction Y y₀) ≅
      twistedChains
        (cosetCoefficients (H.map (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀)) φ R)
        (liftedSimplicesAction X (q y₀)) :=
  haveI := isIso_twistedChainsMap_cosetCoefficientsMap _ H φ R
    (liftedSimplicesMap ⟨q, cov.continuous⟩ y₀)
    fun _ => ⟨liftedSimplexMap_injective cov y₀, liftedSimplexMap_surjective cov y₀⟩
  asIso (twistedChainsMap _ (liftedSimplicesMap ⟨q, cov.continuous⟩ y₀)
    (cosetCoefficientsMap _ H φ R))

/-- The **covering formula** for twisted Alexander modules.  Let `q : Y → X` be a covering map, `H`
a subgroup of `π₁(Y, y₀)` and `φ` a homomorphism from `π₁(X, q(y₀))` to the integers.  In every
degree `i` this is the isomorphism from the twisted Alexander module `H_i(Y; R[π₁(Y)/H][t^{±1}])` of
`Y` for the pullback of `φ` to the twisted Alexander module `H_i(X; R[π₁(X)/q_*(H)][t^{±1}])` of `X`
for `φ` that is induced by the isomorphism `coveringCosetChainsIso` of chains.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.113.
See more: Hillman, Livingston and Naik, Twisted Alexander polynomials of periodic knots,
arXiv:math/0412380, §2, Theorem 6 (Shapiro's Lemma); Friedl and Kim, The Thurston norm, fibered
manifolds and twisted Alexander polynomials, arXiv:math/0505594, 1.2
Convention: an element g of Mathlib's fundamental group, in whose products the right factor is run first, acts on the coefficients by p ⊗ c ↦ t^φ(g) p ⊗ g c; a cohomology class that is evaluated on loops enters as φ⁻¹; φ, H and R are arbitrary. -/
def coveringCosetModuleEquiv (i : ℕ) :
    TwistedAlexanderB.module (φ.comp (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀))
        (Representation.ofMulAction R (FundamentalGroup Y y₀) (FundamentalGroup Y y₀ ⧸ H)) i
      ≃ₗ[R[T;T⁻¹]]
      TwistedAlexanderB.module φ (Representation.ofMulAction R (FundamentalGroup X (q y₀))
        (FundamentalGroup X (q y₀) ⧸ H.map (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀))) i :=
  ((HomologicalComplex.homologyFunctor _ _ i).mapIso
    (coveringCosetChainsIso cov y₀ H φ R)).toLinearEquiv

end Coset

end Published3

end
