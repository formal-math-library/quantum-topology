import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# The internal co-Hom of a module category

Let a monoidal category `C` act on a category `M`. For an object `m` of `M` the functor
`X ↦ X ⊙ₗ m` from `C` to `M` can have adjoints on both sides. Its right adjoint `n ↦ Hom(m, n)` is
the internal Hom, and its left adjoint is the internal co-Hom. For a module category over a finite
tensor category both exist.

## Main definitions

* `Published.ModuleCategory.InternalCohom C m`: an internal co-Hom functor of the object `m`.
-/

namespace Published.ModuleCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ u₁ v₂ u₂

/-- An **internal co-Hom** of the object `m` of a category `M` on which the monoidal category `C`
acts: a functor from `M` to `C` with an adjunction that makes it left adjoint to the functor `X ↦ X
⊙ₗ m`. So there are bijections, natural in `n` and `X`, between the morphisms from its value at `n`
to `X` in `C` and the morphisms `n ⟶ X ⊙ₗ m` in `M`.

See more: dsps-dualizable-tensor-categories p.50
Convention: a term is one left adjoint, which is unique up to a unique isomorphism; its existence is not asserted. The source takes a finite tensor category `C` and a finite module category, where it exists; no more than the action is needed to define it. -/
structure InternalCohom (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂}
    [Category.{v₂} M] [MonoidalLeftAction C M] (m : M) where
  functor : M ⥤ C
  adj : functor ⊣ actionRight C m

end Published.ModuleCategory
