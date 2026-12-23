import Canon.TensorCat.VecG

/-!
# The category `Vec_G` of graded vector spaces

For a group `G` and a commutative ring `k`, `TensorCat.UntwistedVecG k G` is the monoidal
category `Vec_G` of finite-dimensional `G`-graded vector spaces over `k` whose associativity
isomorphisms are identity maps: the category `Vec_G^ω` of `TensorCat.VecG` for the trivial
3-cocycle `ω = 1`. Its category, linear and monoidal structures are those of
`TensorCat.VecG`.
-/

universe u v

open CategoryTheory

namespace TensorCat

/-- The monoidal category `Vec_G` of finite-dimensional `G`-graded vector spaces over `k` and
linear maps that preserve the grading, with the tensor product for which the one-dimensional
space `δ_g` placed in degree `g` and the space `δ_h` have product `δ_g ⊗ δ_h = δ_{gh}`, and
with identity maps for associativity isomorphisms: the category `TensorCat.VecG k ω` for the
trivial 3-cocycle `ω = 1`, with its category, linear and monoidal structures.

In that model an object is a finite `G`-graded set, the homogeneous basis of a graded space,
and a morphism is a matrix whose entries vanish unless row and column have the same degree;
the tensor product takes pairs of basis vectors, with the product of their degrees; the
associator is the reassociation of triples of basis vectors and the unitors forget the basis
vector of the unit object `δ_1`, with no scalars.

See more: dgno-braided-fusion-i p.33
See more: douglas-reutter-fusion-2-categories-4-manifolds p.40
See more: rowell-wang-math-tqc p.29
Convention: `k` may be any commutative ring and `G` any group, a field and a finite group in the source; graded spaces are in the matrix model of `TensorCat.VecG`, a space given by a homogeneous basis and a linear map by its matrix. -/
def UntwistedVecG (k : Type u) [CommRing k] (G : Type v) [Group G] : Type (max 1 v) :=
  VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)

namespace UntwistedVecG

variable (k : Type u) [CommRing k] (G : Type v) [Group G]

instance instCategory : Category.{u} (UntwistedVecG k G) :=
  show Category.{u} (VecG k _) from inferInstance

instance instPreadditive : Preadditive (UntwistedVecG k G) :=
  show Preadditive (VecG k _) from inferInstance

instance instLinear : Linear k (UntwistedVecG k G) :=
  show Linear k (VecG k _) from inferInstance

instance instMonoidalCategory : MonoidalCategory (UntwistedVecG k G) :=
  show MonoidalCategory (VecG k _) from inferInstance

instance instMonoidalPreadditive : MonoidalPreadditive (UntwistedVecG k G) :=
  show MonoidalPreadditive (VecG k _) from inferInstance

instance instMonoidalLinear : MonoidalLinear k (UntwistedVecG k G) :=
  show MonoidalLinear k (VecG k _) from inferInstance

end UntwistedVecG

end TensorCat
