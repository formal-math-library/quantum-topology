/-
The full centre of a module category.
-/
import Canon.TensorCat.DrinfeldCenter
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The full centre of a module category

An object `Z` of the Drinfeld centre of `C` acts on a module category `M` by the module
endofunctor `Z ⊙ₗ -`, whose module structure comes from the half-braiding of `Z`: this is the
central action.  The full centre of `M` is the value at the identity functor of the right adjoint
of the central action, an algebra in the centre.

## Main definitions

* `TensorCat.IsModuleTrace Z φ`: the family `φ m : Z ⊙ₗ m ⟶ m` is a morphism of module
  endofunctors from `Z ⊙ₗ -` to the identity.
* `TensorCat.IsFullCentre C M L`: the algebra `L` of the centre is a full centre of `M`.
-/

universe v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- A morphism of module endofunctors from the central action of `Z` to the identity of `M`: a
family `φ m : Z ⊙ₗ m ⟶ m` natural in `m` whose value at `c ⊙ₗ m` is obtained by moving `Z` past
`c` with its half-braiding and then applying `φ m`. -/
def IsModuleTrace (Z : DrinfeldCenter C)
    (φ : ∀ m : M, (DrinfeldCenter.forget C).obj Z ⊙ₗ m ⟶ m) : Prop :=
  (∀ (m m' : M) (f : m ⟶ m'), (DrinfeldCenter.forget C).obj Z ⊴ₗ f ≫ φ m' = φ m ≫ f) ∧
    ∀ (c : C) (m : M), φ (c ⊙ₗ m) =
      (αₗ ((DrinfeldCenter.forget C).obj Z) c m).inv ≫
        (DrinfeldCenter.halfBraiding Z c).hom ⊵ₗ m ≫
          (αₗ c ((DrinfeldCenter.forget C).obj Z) m).hom ≫ c ⊴ₗ φ m

variable (C M) in
/-- The algebra `L` of the Drinfeld centre of `C` is a **full centre** of the module category `M`:
it is `R (id)` for the right adjoint `R` of the central action, with the algebra structure that
`R` has as a lax monoidal functor.  That is, some morphism `ev` of module endofunctors from
`L ⊙ₗ -` to the identity is universal, every such morphism from a `Z ⊙ₗ -` factoring through it
by exactly one morphism `Z ⟶ L` of the centre, and under `ev` the product of `L` is evaluating
twice and its unit is the unit constraint of the action.

See more: dmno-witt-group-non p.20
Convention: given by the universal property of the value at the identity of the adjoint, for any monoidal category acting on any category; existence, and that it is a Lagrangian algebra for a fusion category and an indecomposable semisimple module category, are theorems. -/
def IsFullCentre (L : DrinfeldCenter C) [MonObj L] : Prop :=
  ∃ ev : ∀ m : M, (DrinfeldCenter.forget C).obj L ⊙ₗ m ⟶ m,
    IsModuleTrace L ev ∧
    (∀ (Z : DrinfeldCenter C) (φ : ∀ m : M, (DrinfeldCenter.forget C).obj Z ⊙ₗ m ⟶ m),
      IsModuleTrace Z φ →
        ∃! g : Z ⟶ L, ∀ m : M, (DrinfeldCenter.forget C).map g ⊵ₗ m ≫ ev m = φ m) ∧
    (∀ m : M,
      (Functor.LaxMonoidal.μ (DrinfeldCenter.forget C) L L ≫ (DrinfeldCenter.forget C).map μ[L]) ⊵ₗ m ≫ ev m =
        (αₗ _ _ m).hom ≫ (DrinfeldCenter.forget C).obj L ⊴ₗ ev m ≫ ev m) ∧
    ∀ m : M,
      (Functor.LaxMonoidal.ε (DrinfeldCenter.forget C) ≫ (DrinfeldCenter.forget C).map η[L]) ⊵ₗ m ≫ ev m = (λₗ m).hom

end TensorCat
