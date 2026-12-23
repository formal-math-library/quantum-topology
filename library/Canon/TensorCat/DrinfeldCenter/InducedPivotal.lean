import Canon.TensorCat.DrinfeldCenter.Rigid
import Canon.Lemmas.DrinfeldCenter.Pivotal

/-!
# The induced pivotal structure on the Drinfeld centre

Let `C` be a pivotal category: a rigid monoidal category with a pivotal structure `a`, a family
of isomorphisms `a X : X ≅ Xᘁᘁ` that is natural in `X` and compatible with the tensor product.
The Drinfeld centre `Z(C)` is rigid: the dual of an object `(Z, γ)` is the dual of `Z` with the
dual half-braiding, so the double dual of `(Z, γ)` lies over the double dual of `Z`.  The
induced pivotal structure on `Z(C)` assigns to `(Z, γ)` the isomorphism `a Z`, which is a
morphism of the centre from `(Z, γ)` to its double dual.

## Main definition

* `TensorCat.DrinfeldCenter.inducedPivotal C`: the induced pivotal structure on the Drinfeld
  centre of the pivotal category `C`.
-/

noncomputable section

namespace TensorCat

namespace DrinfeldCenter

open CategoryTheory MonoidalCategory

universe v u

/-- The *induced pivotal structure* on the Drinfeld centre `Z(C)` of a pivotal category `C`, a
rigid monoidal category with a pivotal structure `a`.  It assigns to each object `(Z, γ)` of the
centre the isomorphism from `(Z, γ)` to its double dual in the centre whose underlying morphism
of `C` is the pivot `a Z : Z ≅ Zᘁᘁ` of the underlying object.  Here the dual of `(Z, γ)` is the
dual of `Z` with the dual half-braiding, and the double dual is the dual of that, so it lies
over `Zᘁᘁ`; the morphism `a Z` commutes with the half-braidings of `(Z, γ)` and of its double
dual, which makes it a morphism of the centre.  The family is natural and compatible with the
tensor product of the centre, so the centre with it is a pivotal category.

Convention: duals are Mathlib's right duals, the left duals of the source, and the half-braiding of an object `Z` of the centre is stored as isomorphisms `Z ⊗ X ≅ X ⊗ Z`, the side that the source leaves free.

See more: egno-tensor-categories p.180
See more: egno-tensor-categories p.180 -/
instance inducedPivotal (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
    [PivotalCategoryB C] : PivotalCategoryB (DrinfeldCenter C) where
  pivotalIso Z :=
    { hom := homMk (PivotalCategoryB.pivotalIso ((forget C).obj Z)).hom (pivotalIso_hom_comm Z)
      inv := homMk (PivotalCategoryB.pivotalIso ((forget C).obj Z)).inv (pivotalIso_inv_comm Z)
      hom_inv_id := hom_ext (PivotalCategoryB.pivotalIso ((forget C).obj Z)).hom_inv_id
      inv_hom_id := hom_ext (PivotalCategoryB.pivotalIso ((forget C).obj Z)).inv_hom_id }
  pivotalIso_naturality f :=
    hom_ext (by
      rw [Functor.map_comp, Functor.map_comp, forget_map_rightAdjointMate,
        forget_map_rightAdjointMate]
      exact PivotalCategoryB.pivotalIso_naturality ((forget C).map f))
  pivotalIso_tensor X Y :=
    hom_ext (by
      rw [Functor.map_comp, forget_map_doubleDualTensorHom, forget_map_tensorHom]
      exact PivotalCategoryB.pivotalIso_tensor ((forget C).obj X) ((forget C).obj Y))

end DrinfeldCenter

end TensorCat
