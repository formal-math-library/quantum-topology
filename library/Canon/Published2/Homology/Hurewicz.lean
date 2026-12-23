/-
The Hurewicz map from the fundamental group to the first homology group.
-/
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Lemmas.Links2.Homology.LoopClass

/-!
# The Hurewicz map in degree one

A loop in a space `X` is a map from the circle to `X` and carries the fundamental class of the
circle to a class in `H₁(X; ℤ)`.  When the loop is given as a path, this is the homology class of
the path, regarded as a singular 1-simplex.

## Main definitions

* `Published2.Homology.hurewiczMap x₀`: the Hurewicz map `π₁(X, x₀) → H₁(X; ℤ)`.
-/

universe u

open AlgebraicTopology

namespace Published2.Homology

/-- The **Hurewicz map** `π₁(X, x₀) → H₁(X; ℤ)`, a homomorphism of groups: it sends the class of a
loop `γ` at `x₀` to the homology class of the singular 1-simplex `γ`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.17.
See more: Friedl, Algebraic Topology I–VI, Ch. 52, Proposition 52.2 and Definition p.1314; Sossinsky,
Topology-2; Cohen, Bundles, Homotopy, and Manifolds, Lemma 7.20
Convention: a loop is a path from `x₀` to `x₀`, defined on the unit interval, which is identified with the standard 1-simplex in such a way that `0` and `1` are the vertices with these numbers; the group `H₁(X; ℤ)` is written multiplicatively. -/
noncomputable def hurewiczMap {X : Type u} [TopologicalSpace X] (x₀ : X) :
    FundamentalGroup X x₀ →* Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :=
  MonoidHom.mk'
    (fun p => Multiplicative.ofAdd (Quotient.lift (fun γ : Path x₀ x₀ =>
      cycleClass ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1
        (γ.toContinuousMap.comp (stdSimplexHomeomorphUnitInterval : C(_, _)))))
      (fun _ _ h => by exact cycleClass_ofSimplex_eq_of_homotopic h) p.toPath))
    (by
      intro p q
      induction p using Path.Homotopic.Quotient.ind with | mk γ =>
      induction q using Path.Homotopic.Quotient.ind with | mk γ' =>
      exact congrArg Multiplicative.ofAdd (cycleClass_ofSimplex_trans γ' γ))

end Published2.Homology
