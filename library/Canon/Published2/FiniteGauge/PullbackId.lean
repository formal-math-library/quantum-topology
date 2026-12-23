/-
Pulling principal bundles back along the identity map.
-/
import Canon.FiniteGauge.PullbackFunctor
import Mathlib.CategoryTheory.NatIso

/-!
# Pulling principal bundles back along the identity map

The pull-back of a principal bundle along the identity map of its base has the pairs
`(proj p, p)` as its points, so it is the bundle itself up to an isomorphism.

## Main definition

* `Published2.FiniteGauge.pullbackIdIso Γ X`: the natural isomorphism from pulling back along the
  identity map of `X` to the identity functor.
-/

universe u v

open CategoryTheory FiniteGauge.PrincipalBundleB

namespace Published2.FiniteGauge

/-- The **natural isomorphism** from the functor that pulls the principal `Γ`-bundles over `X`
back along the identity map of `X` to the identity functor.  At a bundle `P` it is the projection
`(x, p) ↦ p` of the fibre product of `X` and the total space of `P`, and its inverse sends `p` to
the pair of its image in `X` and `p`.

See more: standard textbooks -/
def pullbackIdIso (Γ : Type v) [Group Γ] (X : Type u) [TopologicalSpace X] :
    pullbackFunctor Γ (ContinuousMap.id X) ≅ 𝟭 (_root_.FiniteGauge.PrincipalBundleB Γ X) :=
  NatIso.ofComponents fun P =>
    { hom :=
        { toFun := fun q : {q : X × P.TotalSpace // q.1 = P.proj q.2} => q.1.2
          continuous_toFun := continuous_snd.comp continuous_subtype_val
          map_smul' := fun _ _ => rfl
          proj_toFun := fun q => q.2.symm }
      inv :=
        { toFun := fun p =>
            (⟨(P.proj p, p), rfl⟩ : {q : X × P.TotalSpace // q.1 = P.proj q.2})
          continuous_toFun := Continuous.subtype_mk
            (P.isQuotientCoveringMap.continuous.prodMk continuous_id) _
          map_smul' := fun g p =>
            Subtype.ext (Prod.ext (P.isQuotientCoveringMap.map_smul g) rfl)
          proj_toFun := fun _ => rfl }
      hom_inv_id := Hom.ext (funext fun q => Subtype.ext (Prod.ext q.2.symm rfl))
      inv_hom_id := rfl }

end Published2.FiniteGauge
