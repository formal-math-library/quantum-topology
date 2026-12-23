/-
The one-dimensional graded vector spaces.
-/
import Canon.TensorCat.VecG

/-!
# Graded lines

The finite-dimensional vector spaces graded by a group `G` have, for every element `g` of `G`, the
line in degree `g`.  Over a field these lines are the simple objects of the category.

## Main definitions

* `Published3.gradedLine k ω g`: the line in degree `g`.
-/

universe u v

namespace Published3

/-- The **graded line** `δ_g`: the vector space graded by the group `G` whose component in degree
`g` is the ground ring `k` and whose other components vanish. It is an object of the category
`Vec_G^ω` of the finite-dimensional graded vector spaces, whose associativity is twisted by the
3-cocycle `ω`.

See more: egno-tensor-categories p.44
Convention: any commutative ring `k` and any 3-cocycle `ω`, which does not change the objects; a graded space is given by a homogeneous basis, here one vector. -/
def gradedLine (k : Type u) [CommRing k] {G : Type v} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) (g : G) : TensorCat.VecG k ω :=
  TensorCat.VecG.single k ω g

end Published3
