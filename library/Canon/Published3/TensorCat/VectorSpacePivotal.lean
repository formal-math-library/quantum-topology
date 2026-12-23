/-
The pivotal structure of the category of finite-dimensional vector spaces.
-/
import Canon.Lemmas.TensorCat.VecSpherical

/-!
# The canonical pivotal structure of finite-dimensional vector spaces

The category of finite-dimensional vector spaces over a field is rigid, and the canonical
isomorphisms `V ≅ V**` of the spaces with their double duals make it a pivotal category.
-/

namespace Published3

open CategoryTheory MonoidalCategory TensorCat

universe u

/-- The canonical pivotal structure of the category of finite-dimensional vector spaces over a field
`K`. The pivotal isomorphism `V ≅ V**` is the canonical isomorphism of a space with its double dual:
it sends a vector `v` to the functional `φ ↦ φ v` on the dual space.

See more: egno-tensor-categories p.91 -/
@[instance_reducible]
noncomputable def vectorSpacePivotal (K : Type u) [Field K] :
    PivotalCategoryB (FGModuleCat.{u} K) where
  pivotalIso V := (Module.evalEquiv K V).toFGModuleCatIso
  pivotalIso_naturality f := fgModuleCatDoubleDualIso_naturality K f
  pivotalIso_tensor V W := fgModuleCatDoubleDualIso_tensor K V W

end Published3
