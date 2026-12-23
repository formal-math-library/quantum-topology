import Canon.Lemmas.Links2.DeEquivariantization.FreeTranslation
import Canon.TensorCat.Equivariantization.Basic

/-!
# Free modules as equivariant modules

Let `A` be the algebra of functions on a finite group `G` in a tensor category `D` over the
representations of `G`.  The free modules `A ⊗ X` are equivariant for the action of `G` on the
de-equivariantization `D_G`, the category of `A`-modules.

## Main definition

* `Published2.DeEquivariantization.freeEquivariant T`: the functor from `D` to the equivariant
  objects of `D_G`.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v₁ u₁ u

namespace Published2.DeEquivariantization

open FreeModule

attribute [local instance] CentralFunctor.tensorCategory

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [IsIdempotentComplete D]
  (T : CentralFunctor (Rep.FinDim k G) D)

/-- The functor from a tensor category `D` over the representations of a finite group `G` to the
equivariant objects of its de-equivariantization `D_G`: an object `X` goes to the free module
`A ⊗ X` over the algebra `A` of functions on `G`, on which `G` acts by right translation of the
functions, and a morphism `f` goes to `A ⊗ f`.

Convention: `D` is any idempotent complete monoidal category with a central functor from the representations of `G`, for the source a fusion category; modules are left modules `A ⊗ X`, for the source `X ⊗ A`; `g` sends `a` to `x ↦ a (x * g)`; the tensor structure is `freeEquivariantMonoidal`.

See more: egno-tensor-categories p.267 -/
noncomputable def freeEquivariant : D ⥤ Equivariant T.deEquivAction where
  obj X :=
    { obj := (freeLeft T.regularAlgebra.X).obj X
      u := fun g => freeTranslation T g X
      comm := fun g h => Mod.hom_ext _ _ (by
        change (T.regularTranslation h).hom ▷ X ≫ (T.regularTranslation g).hom ▷ X =
          𝟙 (T.regularAlgebra.X ⊗ X) ≫ (T.regularTranslation (g * h)).hom ▷ X
        rw [Category.id_comp, ← comp_whiskerRight, regularTranslation_comp]) }
  map f := ⟨(freeLeft T.regularAlgebra.X).map f, fun g => Mod.hom_ext _ _
    (whisker_exchange (T.regularTranslation g).hom f)⟩
  map_id X := Equivariant.hom_ext ((freeLeft T.regularAlgebra.X).map_id X)
  map_comp f g := Equivariant.hom_ext ((freeLeft T.regularAlgebra.X).map_comp f g)

end Published2.DeEquivariantization
