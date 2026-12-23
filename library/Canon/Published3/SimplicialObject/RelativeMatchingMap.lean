/-
The relative matching maps of a map of simplicial objects.
-/
import Canon.AlgebraicTopology.Reedy.Latching

/-!
# Relative matching maps

The matching object `M_n X` of a simplicial object `X` is its limit weighted by the boundary of the
`n`-simplex.  A map `f : X ⟶ Y` of simplicial objects is compared in degree `n` with its values on
boundaries by a map from `X_n` to the pullback of `M_n X` and `Y_n` over `M_n Y`.

## Main definition

* `Published3.relativeMatchingMap n f`: this map.
-/

universe v u

open CategoryTheory Limits Opposite Simplicial

namespace Published3

variable {E : Type u} [Category.{v} E] {n : ℕ} {X Y : SimplicialObject E}
  [HasWeightedLimit (∂Δ[n] : SSet.{0}) X] [HasWeightedLimit (∂Δ[n] : SSet.{0}) Y]

/-- The components of the matching map. -/
theorem matchingMap_π {m : SimplexCategoryᵒᵖ} (σ : (∂Δ[n] : SSet.{0}).obj m) :
    X.matchingMap n ≫ Functor.weightedLimObjObjπ (∂Δ[n] : SSet.{0}) X σ =
      X.map (SSet.stdSimplex.objEquiv σ.val).op :=
  (Functor.isLimitWeightedLimCone (∂Δ[n] : SSet.{0}) X).fac _ _ σ

variable (n) in
/-- The `n`-th **relative matching map** `X_n ⟶ M_n X ×_{M_n Y} Y_n` of a map `f : X ⟶ Y` of
simplicial objects: its components are the matching map of `X`, which restricts to the boundary of
the `n`-simplex, and the map `f_n`.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.483.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 4.14;
Goerss–Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537
Convention: the Reedy category is `Δᵒᵖ`, so that the diagrams are simplicial objects; only the two matching objects and the pullback that occur are asked to exist. -/
noncomputable def relativeMatchingMap (f : X ⟶ Y)
    [HasPullback (Functor.weightedLimObjMap (∂Δ[n] : SSet.{0}) f) (Y.matchingMap n)] :
    X.obj (op ⦋n⦌) ⟶
      pullback (Functor.weightedLimObjMap (∂Δ[n] : SSet.{0}) f) (Y.matchingMap n) :=
  pullback.lift (X.matchingMap n) (f.app (op ⦋n⦌)) <|
    Functor.weightedLimObjObj.hom_ext fun σ => by
      rw [Category.assoc, Category.assoc, Functor.weightedLimObjMap_π, matchingMap_π,
        ← Category.assoc, matchingMap_π, f.naturality]

end Published3
