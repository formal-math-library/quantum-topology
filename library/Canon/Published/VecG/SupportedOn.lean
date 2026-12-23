/-
Graded vector spaces supported on a set of degrees.
-/
import Canon.TensorCat.VecG

/-!
# Graded vector spaces supported on a set of degrees

For a subset `S` of a group `G`, the graded vector spaces whose homogeneous components outside
`S` vanish form a full subcategory of the category `Vec_G^ω`. When `S` is a subgroup `H` this is
a tensor subcategory, the copy of `Vec_H` inside `Vec_G^ω`, and over a field there are no other
tensor subcategories.

## Main definition

* `Published.VecG.supportedOn S`: the graded vector spaces supported on `S`, as a class of
  objects of `TensorCat.VecG k ω`.
-/

namespace Published.VecG

open CategoryTheory TensorCat

universe u v

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The graded vector spaces supported on a subset `S` of the group `G`, as a class of objects
of `Vec_G^ω`: all the basis vectors have their degrees in `S`. Over a field, and over any ring
other than the zero ring, this says that the homogeneous component of degree `g` vanishes for
every `g` that is not in `S`. For a subgroup `S` of `G` this is the tensor subcategory of
`Vec_G^ω` that belongs to `S`.

Convention: a full subcategory is given by the class of its objects, and a graded vector space by a homogeneous basis, as in `TensorCat.VecG`; `S` is any subset of `G`, of which subgroups are a special case.

See more: egno-tensor-categories p.97 -/
def supportedOn (S : Set G) : ObjectProperty (VecG k ω) :=
  fun X => ∀ i : X.ι, X.deg i ∈ S

end Published.VecG
