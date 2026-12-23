/-
The tensor functor from a category with a group action to the de-equivariantization of its
equivariantization.
-/
import Canon.CategoryTheory.Monoidal.CategoricalGroup.Basic
import Canon.Lemmas.Published5.InducedModuleMonoidal

/-!
# The tensor functor of induced modules

Let a finite group `G` act on a linear monoidal category `C`, and let `A` be the algebra of
functions on `G` in the category `C^G` of equivariant objects. The tensor product over `A` of the
modules induced from two objects of `C` is the module induced from their tensor product, and `A` is
the module induced from the unit object. This makes the functor of induced modules a tensor functor
from `C` to the de-equivariantization `(C^G)_G`, the category of `A`-modules in `C^G`.

## Main definitions

* `Published5.IsRepCentralFunctor.inducedTensorFunctor`: this tensor functor.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat

universe w v u

attribute [local instance] CentralFunctor.tensorCategory

namespace IsRepCentralFunctor

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {T : GroupAction G C} [Finite G]
  {Φ : CentralFunctor (Rep.FinDim k G) (Equivariant T)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)}
  (h : IsRepCentralFunctor Φ e) [HasFiniteBiproducts C] [∀ g, (T.F g).Additive]
  [MonoidalPreadditive C] [IsIdempotentComplete (Equivariant T)]

/-- The tensor functor from `C` to the modules over the algebra `A` of functions on `G` in the
equivariantization, which sends `X` to the module `Ind X`.

Its tensor structure `Ind X ⊗_A Ind Y ≅ Ind (X ⊗ Y)` is the only one for which the projection from
`Ind X ⊗ Ind Y` to the tensor product over `A`, followed by the isomorphism, is the canonical
morphism to `Ind (X ⊗ Y)`: zero on `T_g X ⊗ T_h Y` for different `g` and `h`, and the isomorphism
with `T_g (X ⊗ Y)` on `T_g X ⊗ T_g Y`. The tensor product over `A` is the coequalizer of the two
actions of `A`, which fixes it up to a unique isomorphism.

See more: dgno-braided-fusion-i p.41
See more: dgno-braided-fusion-i p.54 -/
def inducedTensorFunctor : MonoidalFunctor C (Mod (Equivariant T) Φ.regularAlgebra.X) where
  toFunctor := h.inducedModule
  monoidal := h.existsUnique_inducedMonoidal.choose

end IsRepCentralFunctor

end Published5

end
