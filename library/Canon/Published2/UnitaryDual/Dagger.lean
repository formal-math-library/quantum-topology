/-
The dagger of the unitary dual category.
-/
import Canon.Published2.UnitaryDual.ModuleFunctor

/-!
# The dagger of the unitary dual category

The objects of the unitary dual category of a category `M` with a dagger on which a monoidal
category `C` acts are the unitary module functors from `M` to itself.  The adjoints of the
components of a morphism between two of them form a morphism in the opposite direction.

## Main definitions

* `Published2.UnitaryDual.daggerCategory`: the dagger of the unitary dual category.
-/

universe v₀ u₀ v₁ u₁

namespace Published2.UnitaryDual

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorCat.DaggerCategory

variable (C : Type u₀) [Category.{v₀} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  {M : Type u₁} [Category.{v₁} M] [Preadditive M] [Linear ℂ M] [TensorCat.DaggerCategory M]
  [MonoidalLeftAction C M] [ActionLinear ℂ C M]

/-- The **dagger of the unitary dual category**, when the action of every object of `C` on `M`
commutes with the dagger of `M`: the dagger of a morphism `ν` from `F` to `G` has the components
`(ν m)† : G m ⟶ F m`.

See more: chen-standard-lambda-lattices p.62
See more: reutter-uniqueness-unitary-structure p.3
Convention: the first passage has no action, which is the case in which only the unit object acts, and takes the uniformly bounded transformations; here all transformations of module functors are taken, and for finitely many simple objects all are bounded. -/
@[reducible]
def daggerCategory (hM : ∀ (c : C) {m m' : M} (f : m ⟶ m'), dagger (c ⊴ₗ f) = c ⊴ₗ dagger f) :
    TensorCat.DaggerCategory (unitaryModuleEnd C M).FullSubcategory where
  dagger {F G} :=
    { toFun := fun ν => ObjectProperty.homMk
        ⟨{ app := fun m => dagger ((ModuleEnd.natTrans ν.hom).app m)
           naturality := fun m m' f => by
            have h := congrArg dagger ((ModuleEnd.natTrans ν.hom).naturality (dagger f))
            rw [dagger_comp, dagger_comp, F.property.1, G.property.1, dagger_dagger,
              dagger_dagger] at h
            exact h.symm }, fun c m => by
          have h := congrArg dagger (ModuleEnd.natTrans_μₗ ν.hom c m)
          rw [dagger_comp, dagger_comp, F.property.2, G.property.2, hM] at h
          exact h⟩
      map_add' := fun ν ξ => ObjectProperty.hom_ext _ (ModuleEnd.hom_ext fun m =>
        map_add dagger ((ModuleEnd.natTrans ν.hom).app m) ((ModuleEnd.natTrans ξ.hom).app m))
      map_smul' := fun a ν => ObjectProperty.hom_ext _ (ModuleEnd.hom_ext fun m =>
        map_smulₛₗ dagger a ((ModuleEnd.natTrans ν.hom).app m)) }
  dagger_comp ν ξ := ObjectProperty.hom_ext _ (ModuleEnd.hom_ext fun m =>
    dagger_comp ((ModuleEnd.natTrans ν.hom).app m) ((ModuleEnd.natTrans ξ.hom).app m))
  dagger_dagger ν := ObjectProperty.hom_ext _ (ModuleEnd.hom_ext fun m =>
    dagger_dagger ((ModuleEnd.natTrans ν.hom).app m))

end Published2.UnitaryDual
