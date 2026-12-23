/-
The Hurewicz isomorphism in degree one.
-/
import Canon.Lemmas.Links2.Homology.HurewiczBijective

/-!
# The Hurewicz isomorphism in degree one

## Main definition

* `Published2.Homology.hurewiczIso x₀`: the isomorphism `π₁(X, x₀)ᵃᵇ ≃ H₁(X; ℤ)` for a
  path-connected space `X`.
-/

universe u

open AlgebraicTopology

namespace Published2.Homology

/-- The **Hurewicz isomorphism** `π₁(X, x₀)ᵃᵇ ≃ H₁(X; ℤ)` for a path-connected space `X`: the
isomorphism that the Hurewicz map induces on the abelianisation of the fundamental group.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.17.
See more: Friedl, Algebraic Topology I–VI, Theorem 52.5; Sossinsky, Topology-2, Theorem
(Poincaré–Hurewicz); Lentner–Mierach–Schweigert–Sommerhäuser, Hochschild Cohomology, Modular Tensor
Categories, and Mapping Class Groups I, arXiv:2003.06527
Convention: the group `H₁(X; ℤ)` is written multiplicatively. -/
noncomputable def hurewiczIso {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X) :
    Abelianization (FundamentalGroup X x₀) ≃*
      Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :=
  MulEquiv.ofBijective (Abelianization.lift (hurewiczMap x₀)) (bijective_lift_hurewiczMap x₀)

end Published2.Homology
