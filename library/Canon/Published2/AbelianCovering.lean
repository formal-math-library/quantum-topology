/-
Coverings associated with a homomorphism of the first homology group.
-/
import Canon.Published2.Homology.Hurewicz

/-!
# Coverings associated with a homomorphism of the first homology group

A surjective homomorphism from the first homology group of a space onto a group `G` determines a
connected regular covering with `G` as its group of covering transformations.  For the projection
of `H₁` onto its quotient by the torsion subgroup this is the maximal free abelian covering.

## Main definitions

* `Published2.AbelianCovering.IsAssociated q p`: the map `p : Y → X` is the covering of `X`
  associated with the homomorphism `q : H₁(X) → G`.
-/

universe u v w

open AlgebraicTopology

namespace Published2.AbelianCovering

/-- The continuous map `p : Y → X`, from a space `Y` on which the group `G` acts, is the covering
of `X` **associated with the homomorphism** `q : H₁(X) → G`, that is, with the composition of `q`
and the homomorphism `π₁(X) → H₁(X)`:

* `p` is the quotient covering map of this action, so `G` is the group of covering
  transformations;
* `Y` is path connected;
* a loop in `X` lifts to a path in `Y` from any point `y` over its starting point to the translate
  of `y` by the value of `q` on the homology class of the loop.

See more: kitayama-survey-thurston-norm p.11
Convention: `X` is any space and `q` any homomorphism, which is onto if there is such a covering; in the source `X` is a 3-manifold and `q` is the projection onto the quotient by the torsion. The action of `G` on `Y` is data. -/
def IsAssociated {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {G : Type w} [AddGroup G] [AddAction G Y]
    (q : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X) →+ G) (p : C(Y, X)) : Prop :=
  ∃ hp : IsAddQuotientCoveringMap p G, PathConnectedSpace Y ∧
    ∀ (y : Y) (γ : FundamentalGroup X (p y)),
      (hp.fundamentalGroupToMulOpposite (⟨y, rfl⟩ : p ⁻¹' {p y}) γ).unop =
        AddMonoidHom.toMultiplicative q (Homology.hurewiczMap (p y) γ)

end Published2.AbelianCovering
