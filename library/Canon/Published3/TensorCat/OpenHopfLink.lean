import Canon.RelativeModular
import Canon.TensorCat.Scalar

/-!
# The open Hopf link

In a ribbon category a strand coloured `X` with a circle coloured `Y` around it is an endomorphism
of `X`, natural in `X`. On a simple object it is a scalar, the quotient of the entry `s_{X,Y}` of
the S-matrix by the dimension of `X` when this dimension is not zero. As a function of `Y` this
scalar is a character of the Grothendieck ring.

## Main definitions

* `Published3.openHopfLink θ Y X`: the endomorphism of `X`.
* `Published3.openHopfScalar k θ Y X`: its scalar.
-/

universe w v u

namespace Published3

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The open Hopf link: the endomorphism `(id ⊗ Tr)(c_{Y,X} ∘ c_{X,Y})` of `X`, drawn as a strand
coloured `X` with a circle coloured `Y` around it.

Convention: the source's ribbon structure is the argument `θ`, any automorphism of the identity functor; the trace over `Y` is the right partial trace of the pivotal structure that belongs to `θ`.

See more: egno-tensor-categories p.243 -/
def openHopfLink (θ : 𝟭 C ≅ 𝟭 C) (Y X : C) : X ⟶ X :=
  RelativeModular.encircle θ Y X

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- The scalar `h_X(Y)` by which the open Hopf link with the circle `Y` acts on the object `X`,
for an object `X` whose endomorphisms are the scalars. It satisfies `dim(X) h_X(Y) = s_{X,Y}`.

Convention: the value is `0` when the open Hopf link is not a unique multiple of the identity of `X`, which does not happen for the simple objects of the source.

See more: egno-tensor-categories p.243 -/
noncomputable def openHopfScalar (θ : 𝟭 C ≅ 𝟭 C) (Y X : C) : k :=
  TensorCat.endScalar k (openHopfLink θ Y X)

end Published3
