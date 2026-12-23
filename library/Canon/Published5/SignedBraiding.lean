/-
The braiding of graded vector spaces with the sign of the non-semisimple theories.
-/
import Canon.GradedObject.ModuleCat
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.GradedObject.Braiding

/-!
# The signed braiding of graded vector spaces

The graded vector spaces of the non-semisimple topological quantum field theory at the level `r`
have the usual exchange of the factors of a tensor product for odd `r`, and the exchange of super
vector spaces for even `r`.

## Main definitions

* `Published5.signedBraiding r V W`: the exchange of the factors with the sign of the level `r`.
-/

open CategoryTheory MonoidalCategory

universe u

noncomputable section

namespace Published5

variable {K : Type u} [Field K]

/-- The **signed braiding** of the level `r`: the symmetric braiding that the category of
`ℤ`-graded vector spaces and maps of degree `0` carries as the target of the field theories of this
level.  For `V` and `W` it is the map from `V ⊗ W` to `W ⊗ V` that sends `x ⊗ y` to
`(-1) ^ ((r - 1) * k * l) • y ⊗ x`, where `x` has the degree `k` and `y` the degree `l`.  For odd
`r` it exchanges the two factors without a sign, and for even `r` it is the braiding of super vector
spaces.

See more: bcgp-non-semisimple-tqft p.3; bcgp-non-semisimple-tqft p.1
Convention: the graded tensor product is Mathlib's, whose part of degree `j` is the direct sum of the `V k ⊗ W l` with `k + l = j`; the map is given by its restrictions to these summands. -/
def signedBraiding (r : ℕ) (V W : GradedObject ℤ (ModuleCat.{u} K)) : V ⊗ W ⟶ W ⊗ V := fun _ =>
  GradedObject.Monoidal.tensorObjDesc fun k l h =>
    ((r - 1 : ℤ) * k * l).negOnePow • ((β_ (V k) (W l)).hom ≫
      GradedObject.Monoidal.ιTensorObj W V l k _ (by rw [add_comm, h]))

end Published5
