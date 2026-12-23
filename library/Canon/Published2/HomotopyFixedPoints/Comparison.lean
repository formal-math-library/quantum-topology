import Canon.Published2.HomotopyFixedPoints.FixedPoints

/-!
# From fixed points to homotopy fixed points

A homotopy fixed point of a simplicial set `X` with an action of a simplicial group `G` is an
equivariant map from the universal space `EG` to `X`. The constant ones come from the fixed points.

## Main definitions

* `Published2.HomotopyFixedPoints.comparison G X`: the map `X^G → X^{hG}`.
* `Published2.HomotopyFixedPoints.toMap r`: the map `EG → X` that underlies a homotopy fixed point.
-/

open CategoryTheory Simplicial HigherCat

universe u

namespace Published2.HomotopyFixedPoints

variable (G X : SSet.{u}) [GrpObj G] [ModObj G X]

/-- The comparison map `X^G → X^{hG}` from the fixed points to the homotopy fixed points: a fixed
point goes to the constant map from the universal space `EG` to `X` at this point, that is, to its
composite with the map from `EG` to a point.

See more: schwede-symmetric-spectra p.432
See more: standard textbooks -/
def comparison : (fixedPoints G X).toSSet ⟶ homotopyFixedPoints G X where
  app n := ↾fun x =>
    ⟨{ app := fun _ b => ↾fun _ => X.map b x.1
       naturality := fun θ b => by
        ext
        exact Functor.map_comp_apply X b θ x.1 },
      fun c b g _ => (x.2 c b g).symm⟩
  naturality n m θ := by
    ext x
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext
    exact (Functor.map_comp_apply X θ b x.1).symm

variable {G X} in
/-- The map of simplicial sets from the universal space `EG` to `X` that underlies a homotopy fixed
point of `X`, its equivariance being forgotten.

See more: schwede-symmetric-spectra p.432
See more: standard textbooks -/
def toMap (r : (homotopyFixedPoints G X) _⦋0⦌) : homotopyFixedPoints.universalSpace G ⟶ X where
  app c := r.1.app c (c.unop.const ⦋0⦌ 0).op
  naturality c _ θ := r.1.naturality θ (c.unop.const ⦋0⦌ 0).op

end Published2.HomotopyFixedPoints
