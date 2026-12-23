/-
Module categories whose internal Hom is exact in each variable.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom
import Mathlib.CategoryTheory.Limits.ExactFunctor

/-!
# Biexact internal Homs

The internal Hom of a module category `M` over `C` is a functor of two variables, contravariant in
the first. `Published2.InternalHom.IsBiexact C M` says that it is exact in each of them. Among the
module categories over a finite multitensor category these are the exact ones.
-/

namespace Published2.InternalHom

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ u₁ v₂ u₂

/-- The internal Hom of `M` over `C` is *biexact*: for all objects `m` and `n` of `M` the functors
`Hom(m, -)` from `M` to `C` and `Hom(-, n)` from the opposite category of `M` to `C` are exact.

Convention: exact means that finite limits and finite colimits are preserved, which for an additive functor of abelian categories is exactness; so the condition is stated for any monoidal category `C` that acts on a category `M` with internal Homs.

See more: etingof-ostrik-finite-tensor-categories p.15
See more: egno-tensor-categories p.165 -/
structure IsBiexact (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (M : Type u₂)
    [Category.{v₂} M] [MonoidalLeftAction C M] [HasInternalHom C M] : Prop where
  exact_right (m : M) : exactFunctor M C (internalHomFunctor C m)
  exact_left (n : M) : exactFunctor Mᵒᵖ C ((internalHomBifunctor C M).flip.obj n)

end Published2.InternalHom
