/-
The bilinear form for which linear relations between two symplectic spaces can be Lagrangian.
-/
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.Prod

/-!
# The form of linear relations

A linear relation from `V` to `W` is a subspace of `V × W`.  If `V` and `W` carry bilinear forms, a
linear map from `V` to `W` respects them exactly when its graph is isotropic for a form on the
product, the form of `W` minus the form of `V`.  The Lagrangian relations between symplectic spaces
are the Lagrangian subspaces for this form.

## Main definition

* `Published3.relationForm β β'`: the form `-β ⊕ β'` on `V × W`.
-/

namespace Published3

variable {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The bilinear form `-β ⊕ β'` on `V × W`, for bilinear forms `β` on `V` and `β'` on `W`: the
orthogonal sum of `β'` and of the opposite of `β`.

See more: funar-torus-bundles-not p.14
Convention: the source has `V = W`, the homology of a surface, with its intersection form `β = β'`. -/
def relationForm (β : LinearMap.BilinForm K V) (β' : LinearMap.BilinForm K W) :
    LinearMap.BilinForm K (V × W) :=
  (-β).comp (LinearMap.fst K V W) (LinearMap.fst K V W) +
    β'.comp (LinearMap.snd K V W) (LinearMap.snd K V W)

end Published3
