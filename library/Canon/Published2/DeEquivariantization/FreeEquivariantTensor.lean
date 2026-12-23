import Canon.Lemmas.Links2.DeEquivariantization.FreeEquivariantTensor
import Canon.Published2.DeEquivariantization.FreeTensor

/-!
# The tensor functor to the equivariant modules

Let `D` be a tensor category over the representations of a finite group `G`.  The functor from `D`
to the equivariant objects of the de-equivariantization `D_G` is a tensor functor.

## Main definition

* `Published2.DeEquivariantization.freeEquivariantMonoidal T`: its tensor structure.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v₁ u₁ u

namespace Published2.DeEquivariantization

open FreeModule

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [IsIdempotentComplete D]
  (T : CentralFunctor (Rep.FinDim k G) D)

/-- The equivariant free module on the unit object is the unit object. -/
noncomputable def freeEquivariantUnitIso :
    𝟙_ (Equivariant T.deEquivAction) ≅ (freeEquivariant T).obj (𝟙_ D) :=
  letI := freeMonoidal T
  (Equivariant.isoMk (X := (freeEquivariant T).obj (𝟙_ D)) (Y := 𝟙_ (Equivariant T.deEquivAction))
    (Functor.Monoidal.εIso (freeLeft T.regularAlgebra.X)).symm (isHom_eta T)).symm

/-- The equivariant free module on a tensor product is the tensor product of the equivariant free
modules. -/
noncomputable def freeEquivariantTensorIso (X Y : D) :
    (freeEquivariant T).obj X ⊗ (freeEquivariant T).obj Y ≅ (freeEquivariant T).obj (X ⊗ Y) :=
  letI := freeMonoidal T
  (Equivariant.isoMk (X := (freeEquivariant T).obj (X ⊗ Y))
    (Y := (freeEquivariant T).obj X ⊗ (freeEquivariant T).obj Y)
    (Functor.Monoidal.μIso (freeLeft T.regularAlgebra.X) X Y).symm (isHom_delta T X Y)).symm

/-- The tensor structure of the functor from a tensor category `D` over the representations of a
finite group `G` to the equivariant objects of its de-equivariantization `D_G`, which sends `X` to
the free module `A ⊗ X` with the action of `G` on `A`.  The isomorphisms of the free module functor,
`(A ⊗ X) ⊗_A (A ⊗ Y) ≅ A ⊗ (X ⊗ Y)` and `A ≅ A ⊗ 𝟙`, commute with the actions of `G`.

Convention: `D` is any idempotent complete monoidal category with a central functor from the representations of `G`, for the source a fusion category; the free modules are left modules `A ⊗ X`, for the source `X ⊗ A`; `g` sends `a` to `x ↦ a (x * g)`.

See more: egno-tensor-categories p.267 -/
@[instance_reducible]
noncomputable def freeEquivariantMonoidal : (freeEquivariant T).Monoidal :=
  letI := freeMonoidal T
  Functor.CoreMonoidal.toMonoidal
    { εIso := freeEquivariantUnitIso T
      μIso := freeEquivariantTensorIso T
      μIso_hom_natural_left := fun f X => Equivariant.hom_ext
        (Functor.LaxMonoidal.μ_natural_left (freeLeft T.regularAlgebra.X) f X)
      μIso_hom_natural_right := fun X f => Equivariant.hom_ext
        (Functor.LaxMonoidal.μ_natural_right (freeLeft T.regularAlgebra.X) X f)
      associativity := fun X Y Z => Equivariant.hom_ext
        (Functor.LaxMonoidal.associativity (freeLeft T.regularAlgebra.X) X Y Z)
      left_unitality := fun X => Equivariant.hom_ext
        (Functor.LaxMonoidal.left_unitality (freeLeft T.regularAlgebra.X) X)
      right_unitality := fun X => Equivariant.hom_ext
        (Functor.LaxMonoidal.right_unitality (freeLeft T.regularAlgebra.X) X) }

end Published2.DeEquivariantization
