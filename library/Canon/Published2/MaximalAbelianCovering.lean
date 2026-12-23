/-
The fundamental group of a maximal abelian covering.
-/
import Canon.Lemmas.Links2.MaximalAbelianCovering

/-!
# The fundamental group of a maximal abelian covering

## Main definition

* `Published2.MaximalAbelianCovering.fundamentalGroupEquiv`: the fundamental group of the maximal
  abelian covering of `X` is the commutator subgroup of the fundamental group of `X`.
-/

universe u

open AlgebraicTopology

namespace Published2.MaximalAbelianCovering

/-- For a maximal abelian covering `p : E → X`, also called the universal abelian covering, and a
point `x` of `E`: the **isomorphism of `π₁(E, x)` with the commutator subgroup** of
`π₁(X, p x)` that sends the class of a loop in `E` to the class of its image in `X`.

See more: dunfield-alexander-thurston-norms p.5
Convention: for any space `X` that has a maximal abelian covering; the source takes a 3-manifold. -/
noncomputable def fundamentalGroupEquiv {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
    [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)}
    (hp : IsMaximalAbelianCovering p) (x : E) :
    FundamentalGroup E x ≃* commutator (FundamentalGroup X (p x)) :=
  (MonoidHom.ofInjective (f := FundamentalGroup.map p x)
    (hp.1.isCoveringMap.injective_path_homotopic_map x x)).trans
      (MulEquiv.subgroupCongr (hp.range_map_eq_commutator x))

end Published2.MaximalAbelianCovering
