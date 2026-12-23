/-
The section of the action of a separable algebra on a local module.
-/
import Canon.Lemmas.Links3.TensorCat.LocalModuleSection

/-!
# The section of the action of a separable algebra

A module `M` over a separable algebra `A` is a direct summand of the free module `M ⊗ A`: the action
`M ⊗ A ⟶ M` has a section that is a morphism of modules.

## Main definitions

* `Published3.IsModuleSection M f`: the morphism `f : M ⟶ M ⊗ A` of modules is a section of the
  action on `M`.
* `Published3.localModSection s hs hl hr M`: the section of the action on the local module `M`, for
  a section `s` of the multiplication of `A`.
-/

universe v u

namespace Published3

open CategoryTheory MonoidalCategory MonObj TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A]

/-- The morphism `f : M ⟶ M ⊗ A` is a morphism of modules and a section of the action on `M`. -/
def IsModuleSection (M : LocalMod A) (f : M.X ⟶ M.X ⊗ A) : Prop :=
  M.act ≫ f = f ▷ A ≫ (α_ M.X A A).hom ≫ M.X ◁ μ[A] ∧ f ≫ M.act = 𝟙 M.X

/-- The **section of the action** of a separable algebra `A` on a local module `M`. Let
`s : A ⟶ A ⊗ A` be a morphism of bimodules with `s ≫ μ = 𝟙 A`, and write `p' ⊗ p''` for the image of
the unit under `s`. The section is the morphism `m ↦ m p' ⊗ p''` of modules from `M` to the free
module `M ⊗ A`.

See more: standard notion (a module over a separable algebra is a direct summand of a free module) -/
def localModSection (s : A ⟶ A ⊗ A) (hs : s ≫ μ[A] = 𝟙 A)
    (hl : A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ s)
    (hr : s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ s) (M : LocalMod A) :
    {f : M.X ⟶ M.X ⊗ A // IsModuleSection M f} :=
  ⟨(ρ_ M.X).inv ≫ M.X ◁ (η[A] ≫ s) ≫ (α_ M.X A A).inv ≫ M.act ▷ A,
    LocalMod.act_comp_section M hl hr rfl, LocalMod.section_comp_act M hs rfl⟩

end Published3
