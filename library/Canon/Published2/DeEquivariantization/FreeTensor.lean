import Canon.Lemmas.Links2.DeEquivariantization.FreeTensor

/-!
# The free module functor of a de-equivariantization

Let `D` be a tensor category over the representations of a finite group `G`, and let `A` be the
algebra of functions on `G` in `D`.  The modules over `A` are the de-equivariantization `D_G`, and
the free module functor `D ⥤ D_G`, which sends `X` to `A ⊗ X`, is a tensor functor.

## Main definitions

* `Published2.DeEquivariantization.tensorFree T M Y`: the isomorphism `M ⊗ Y ≅ M ⊗_A (A ⊗ Y)`.
* `Published2.DeEquivariantization.freeMonoidal T`: the tensor structure of the free module functor.
-/

open CategoryTheory MonoidalCategory

universe v₁ u₁ u

namespace Published2.DeEquivariantization

open FreeModule

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [IsIdempotentComplete D]
  (T : CentralFunctor (Rep.FinDim k G) D)

/-- In the de-equivariantization `D_G` of a tensor category `D` over the representations of a finite
group `G`, the tensor product of a module `M` over the algebra `A` of functions on the group and the
free module on `Y` is `M ⊗ Y`: the isomorphism `M ⊗ Y ≅ M ⊗_A (A ⊗ Y)` in `D` that sends `m ⊗ y` to
the class of `m ⊗ (1 ⊗ y)`.

Convention: `A` is the algebra of functions on a finite group in a tensor category over its representations, as in the first source; the second has any commutative algebra of a braided category and the free module as the first factor.

See more: dgno-braided-fusion-i p.42
See more: kirillov-ostrik-ade p.7 -/
noncomputable def tensorFree (M : Mod D T.regularAlgebra.X) (Y : D) :
    M.X ⊗ Y ≅ (M ⊗ (freeLeft T.regularAlgebra.X).obj Y).X :=
  haveI := isIso_whiskerLeft_freeUnit_projection T.tensorCategory_spec.1 M Y
  asIso (M.X ◁ freeUnit T.regularAlgebra.X Y ≫ projection M Y)

/-- The tensor structure of the free module functor from a tensor category `D` over the
representations of a finite group to its de-equivariantization `D_G`, the category of modules over
the algebra `A` of functions on the group with the tensor product over `A`.

Forgetting the action of `A` is lax monoidal by the projections `M ⊗ N ⟶ M ⊗_A N`, so its left
adjoint `X ↦ A ⊗ X` is oplax monoidal, with the comparison `A ⊗ (X ⊗ Y) ⟶ (A ⊗ X) ⊗_A (A ⊗ Y)` that
sends `x ⊗ y` to the class of `(1 ⊗ x) ⊗ (1 ⊗ y)`.  These comparisons are isomorphisms.

Convention: `D` is any idempotent complete monoidal category with a central functor from the representations; the source takes a Karoubian tensor category over a field.

See more: dgno-braided-fusion-i p.42
See more: kirillov-ostrik-ade p.7 -/
@[instance_reducible]
noncomputable def freeMonoidal : (freeLeft T.regularAlgebra.X).Monoidal :=
  letI := oplaxMonoidal T
  haveI := isIso_eta T.tensorCategory_spec.1
  haveI := isIso_delta T.tensorCategory_spec.1
  Functor.Monoidal.ofOplaxMonoidal (freeLeft T.regularAlgebra.X)

end Published2.DeEquivariantization
