import Canon.TensorCat.Pivotal
import Canon.TensorCat.Unitary

/-!
# Unitary pivotal structures

On a tensor category with a dagger a pivotal structure is unitary when it is the one induced by
the dagger and the chosen duals: the adjoint of every coevaluation is the evaluation on the other
side. There is at most one on given duals; in a unitary fusion category, when it is spherical,
the dimensions of the simple objects are positive.

## Main definitions

* `TensorCat.IsUnitaryPivotal C`: the pivotal structure of `C` is that of the dagger.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory

/-- The pivotal structure `φ` of `C` is **unitary**: it is the one that the dagger induces on the
chosen duals, that is `coev_X† = ev_{X*} ∘ (φ_X ⊗ 1)` for every object `X`; equivalently
`φ_X = (coev_X† ⊗ 1) ∘ (1 ⊗ coev_{X*})`, and then the dual functor is a unitary dual functor.

See more: chen-standard-lambda-lattices p.33
Convention: the duals are Mathlib's right duals; the dagger is any dagger, the source's setting being a rigid C*-tensor category, which is assumed where the notion is used. -/
def IsUnitaryPivotal (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [DaggerCategory C] : Prop :=
  ∀ X : C, dagger (η_ X (Xᘁ : C)) =
    (PivotalCategoryB.pivotalIso X).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)

end TensorCat
