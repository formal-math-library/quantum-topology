/-
The coaction of a representation of a group functor through a point.
-/
import Canon.Published2.GroupFunctor.Rep

/-!
# The coaction through a point

Let `V` be a representation of a group functor `G` over a commutative ring `k`, and `w` a point of
`G` with values in a `k`-algebra `U`.  Acting with `w` is a linear map `V → U ⊗ V`.  If `G` is an
affine group scheme with coordinate ring `U` and `w` is its universal point, then every point of `G`
acts through `w`, and this map is the coaction that makes `V` a comodule.

## Main definitions

* `Published2.GroupFunctor.Rep.coaction V w`: the coaction through the point `w`.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace Published2.GroupFunctor.Rep

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (V : Rep G)

/-- The **coaction of a representation** `V` of `G` through a point `w` of `G(U)`: the linear map
from `V` to `U ⊗ V` that sends `v` to `w (1 ⊗ v)`.

See more: Gille, Introduction to reductive group schemes over rings, Section 6
Convention: the algebra is the left factor; a standard treatment takes for `w` the universal point of an affine group scheme, here any point is allowed. -/
def coaction {U : CommAlgCat.{u} k} (w : G.obj U) : V →ₗ[k] U ⊗[k] V :=
  (V.act U w).restrictScalars k ∘ₗ TensorProduct.mk k U V 1

end Published2.GroupFunctor.Rep
