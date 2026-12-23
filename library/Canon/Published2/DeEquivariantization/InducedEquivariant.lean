import Canon.Published2.DeEquivariantization.InducedTranslation
import Canon.Published2.EquivariantFunctor.Basic

/-!
# Induction as an equivariant functor

Let a finite group `G` act on a linear monoidal category `C`, and let `A` be the algebra of
functions on `G` in the equivariantization of `C`. The group acts on the `A`-modules too, by right
translations of the functions, and the functor from `C` to the `A`-modules is `G`-equivariant.

## Main definitions

* `Published2.DeEquivariantization.inducedEquivariant he`: this equivariant functor.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

noncomputable section

namespace Published2.DeEquivariantization

attribute [local instance] CentralFunctor.tensorCategory

variable {k : Type w} [Field k] {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {a : GroupAction G C}
  [∀ g, (a.F g).Linear k] [HasFiniteBiproducts C] [IsIdempotentComplete (Equivariant a)]
  {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V).obj)}

/-- The functor from `C` to the de-equivariantization of its equivariantization, as a functor that
is equivariant for the actions of `G` on `C` and on the modules.

See more: dgno-braided-fusion-i p.36 -/
def inducedEquivariant
    (he : Equivariant.IsRepEmbeddingVia (T.toFunctor ⋙ Center.forget (Equivariant a)) e) :
    EquivariantFunctor a.toCategoryGroupAction T.deEquivAction.toCategoryGroupAction where
  functor := inducedFunctor he
  iso := inducedTranslation he
  isEquivariant g h X := Mod.hom_ext _ _ <| Equivariant.hom_ext <|
    (sumTranslation_comp a.toCategoryGroupAction g h X).trans <|
      congrArg (_ ≫ ·) (Category.comp_id _).symm

end Published2.DeEquivariantization
