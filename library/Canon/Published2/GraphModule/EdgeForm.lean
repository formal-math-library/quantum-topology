/-
The bilinear forms on the edges of the graph of a module category.
-/
import Canon.TensorCat.Scalar
import Mathlib.CategoryTheory.Functor.Basic

/-!
# The edge forms of an endofunctor with a cap

Let `F` be a linear endofunctor of a semisimple category `M` with a cap, a natural transformation
from `F ∘ F` to the identity, for example the action of a self-dual object on a module category. The
graph of `F` has the simple objects of `M` as vertices, and the space `Hom(L, F L')` counts its
edges between `L` and `L'`. The cap pairs the edges from `L` to `L'` with the edges from `L'` to
`L`.

## Main definitions

* `Published2.GraphModule.edgeForm k ε f g`: the value of this pairing.
-/

noncomputable section

namespace Published2.GraphModule

open CategoryTheory

universe w v u

/-- The **edge form** of an endofunctor `F` with a cap `ε : F ∘ F ⟶ 𝟭`: for a simple object `L` and
any `L'`, the value on `f : L ⟶ F L'` and `g : L' ⟶ F L` is the scalar by which the composite
`L ⟶ F L' ⟶ F (F L) ⟶ L` of `f`, `F g` and `ε` acts on `L`. When the spaces `Hom(L, F L')` and
`Hom(L', F L)` are spanned by one vector each, the value on these is the weight of the directed edge
from `L` to `L'`.

See more: standard notion (P. Etingof and V. Ostrik, Module categories over representations of SL_q(2) and graphs)
Convention: the scalar is read by `TensorCat.endScalar`, which gives `0` for an endomorphism that is not a unique multiple of the identity; for a simple object over an algebraically closed field this does not happen. -/
def edgeForm (k : Type w) [Field k] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
    {F : M ⥤ M} (ε : F ⋙ F ⟶ 𝟭 M) {L L' : M} (f : L ⟶ F.obj L') (g : L' ⟶ F.obj L) : k :=
  TensorCat.endScalar k (f ≫ F.map g ≫ ε.app L)

end Published2.GraphModule

end
