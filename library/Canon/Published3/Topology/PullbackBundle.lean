import Canon.Lemmas.Links3.Topology.PullbackBundle
import Canon.Topology.PrincipalBundle

/-!
# Pullbacks of principal bundles

* `Published3.pullbackBundle P f`: the pullback of the principal bundle `P` along the map `f`.
-/

namespace Published3

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]

/-- The **pullback** `f^*P` of a principal `G`-bundle `P` over `X` along a continuous map
`f : Y → X`: the principal `G`-bundle over `Y` whose total space consists of the pairs `(y, p)` of
points of `Y` and of `P` with `p` over `f y`. The projection sends `(y, p)` to `y`, and the group
acts on `p`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.104.
See more: Cohen, Bundles, Manifolds, and Homotopy (draft), Ch. 2 §2.1, Proposition 2.8; Freed,
Differential geometry (lecture notes), (13.30); Nicolaescu, Lectures on the Geometry of Manifolds,
Definition 8.1.17
Original citation: Husemoller, Fibre Bundles.
See more: standard notion (Freed, Differential Geometry (lecture notes), (12.13) and (13.30): the induced
principal bundle; Nicolaescu, Lectures on the Geometry of Manifolds, Definition 8.1.17)
Convention: the bundles are principal bundles, with the action of the group that makes them so. -/
def pullbackBundle (P : PrincipalBundleB G X) (f : C(Y, X)) : PrincipalBundleB G Y :=
  letI : MulAction G {q : Y × P.TotalSpace // P.proj q.2 = f q.1} :=
    { smul := fun g q => ⟨(q.1.1, g • q.1.2), (P.isPrincipalBundle.map_smul g q.1.2).trans q.2⟩
      one_smul := fun _ => Subtype.ext (Prod.ext rfl (one_smul G _))
      mul_smul := fun _ _ _ => Subtype.ext (Prod.ext rfl (mul_smul _ _ _)) }
  { TotalSpace := {q : Y × P.TotalSpace // P.proj q.2 = f q.1}
    proj := fun q => q.1.1
    isPrincipalBundle := P.isPrincipalBundle.pullback f fun _ _ => rfl }

end Published3
