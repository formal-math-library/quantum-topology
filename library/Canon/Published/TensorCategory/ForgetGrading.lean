import Canon.TensorCat.VecG
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# The forgetful functor from graded vector spaces to vector spaces

Let `G` be a group and `ω` a 3-cocycle on `G` with values in the units of `k`. Forgetting the
grading is a functor from the category `Vec_G^ω` of finite-dimensional `G`-graded vector spaces to
the category of finite-dimensional vector spaces.

## Main definition

* `Published.TensorCategory.forgetGrading k ω`: the forgetful functor `Vec_G^ω ⥤ Vec`.
-/

noncomputable section

universe u v

open CategoryTheory TensorCat groupCohomology

namespace Published.TensorCategory

/-- The forgetful functor `Vec_G^ω ⥤ Vec` from the `G`-graded vector spaces with associator `ω` to
the vector spaces, both of finite dimension over `k`. A graded space with homogeneous basis `ι` goes
to the vector space `k^ι` of the functions on `ι`, that is, of the coordinate vectors; a morphism
goes to the linear map with the same matrix, `v ↦ v M` on row vectors. The degrees of the basis
vectors and the cocycle are forgotten.

Convention: `k` may be any commutative ring, where the source has a field; the vector spaces are then the finitely generated modules.

See more: egno-tensor-categories p.108 -/
def forgetGrading (k : Type u) [CommRing k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ) :
    VecG k ω ⥤ FGModuleCat.{u} k where
  obj X := FGModuleCat.of k (X.ι → k)
  map f := FGModuleCat.ofHom (VecG.mat f).vecMulLinear
  map_id _ := FGModuleCat.hom_ext (LinearMap.ext fun x => Matrix.vecMul_one x)
  map_comp f g := FGModuleCat.hom_ext
    (LinearMap.ext fun x => (Matrix.vecMul_vecMul x (VecG.mat f) (VecG.mat g)).symm)

end Published.TensorCategory

end
