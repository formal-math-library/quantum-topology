/-
The S-matrix of a ribbon category, with entries in the endomorphisms of the unit object.
-/
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The S-matrix of a ribbon category

* `TensorCat.ribbonSMatrix hθ`: the square array `(s_{X,Y})` labelled by the simple objects of
  a braided monoidal category with duals and a ribbon structure `θ`, where `s_{X,Y}` is the
  trace with respect to `θ` of the double braiding of `X` with `Y`.

No ground field is needed: the entries are endomorphisms of the unit object. `Sanity.lean`
compares the array with the matrix of scalars `TensorCat.sMatrix` of a linear category, proves
its symmetry, its invariance under isomorphisms of the labels and its row of the unit object,
and computes it for vector spaces, for the semion and for the pointed category of the group
of order three.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

universe v u

/-- The **S-matrix** of a ribbon category, a braided monoidal category with duals and a ribbon
structure `θ`, that is, a twist compatible with duals (`IsRibbon θ`): the square array
`S = (s_{X,Y})` whose rows and whose columns are labelled by the simple objects, the entry
`s_{X,Y}` being the quantum trace with respect to `θ` of the double braiding
`c_{Y,X} ∘ c_{X,Y}` of `X ⊗ Y`.  The entries are endomorphisms of the unit object.

Convention: the labels are the simple objects themselves, not their isomorphism classes; isomorphic labels have equal rows and equal columns. No ground field is asked, an entry being an endomorphism of the unit object.

See more: eno-weakly-group-theoretical p.6
See more: eno-weakly-group-theoretical p.6 -/
def ribbonSMatrix {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (_hθ : IsRibbon θ) :
    Matrix {X : C // Simple X} {X : C // Simple X} (End (𝟙_ C)) :=
  Matrix.of fun X Y => sPairing θ X.1 Y.1

end TensorCat
