/-
Bimodule functors between bimodule categories, and bimodule transformations between them.
-/
import Canon.TensorCat.Bimodule
import Canon.TensorCat.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Bimodule functors and bimodule transformations

Mathlib records that a functor `F` commutes with a left action of `C`, or a right action
of `D`, as instances `F.LeftLinear C` and `F.RightLinear D`: natural isomorphisms
`δₗ F c m : F (c ⊙ₗ m) ⟶ c ⊙ₗ F m` and `δᵣ F m d : F (m ⊙ᵣ d) ⟶ F m ⊙ᵣ d` with their
associativity and unit laws. A bimodule functor between `C`–`D`-bimodule categories
carries both, compatibly with the middle associators, and is right exact linear.

* `TensorCat.BimoduleFunctor k C D M N`: bimodule functors from `M` to `N`.
* `TensorCat.IsBimoduleTransformation C D η`: the natural transformation `η` commutes with
  the left and right lineators of its source and target.

Identities, composites and the category of bimodule functors are in
`Canon.TensorCat.BimoduleFunctorCategory`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section BimoduleFunctor

variable (k : Type w) [Field k]
variable (C D : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]

/-- A bimodule functor between `C`–`D`-bimodule categories `M` and `N` whose underlying
categories are `k`-linear: a functor `M ⥤ N` that is right exact linear, together with
isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m` and `F (m ⊙ᵣ d) ≅ F m ⊙ᵣ d` that are natural and
satisfy the associativity and unit laws for each of the two actions (Mathlib's
`Functor.LeftLinear` and `Functor.RightLinear`), and that are compatible with the middle
associators: the two ways from `F ((c ⊙ₗ m) ⊙ᵣ d)` to `c ⊙ₗ (F m ⊙ᵣ d)` agree.

See more: dsps-dualizable-tensor-categories p.40 -/
structure BimoduleFunctor (M N : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
    [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory C D N] where
  /-- The underlying functor. -/
  toFunctor : M ⥤ N
  /-- The isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m` with their coherence. -/
  [leftLinear : toFunctor.LeftLinear C]
  /-- The isomorphisms `F (m ⊙ᵣ d) ≅ F m ⊙ᵣ d` with their coherence. -/
  [rightLinear : toFunctor.RightLinear D]
  isRightExactLinear : IsRightExactLinear k toFunctor
  middle : ∀ (c : C) (m : M) (d : D),
    toFunctor.map (BimoduleCategory.middleAssocIso c m d).hom ≫ δₗ toFunctor c (m ⊙ᵣ d) ≫
        (c ⊴ₗ δᵣ toFunctor m d) =
      δᵣ toFunctor (c ⊙ₗ m) d ≫ (δₗ toFunctor c m ⊵ᵣ d) ≫
        (BimoduleCategory.middleAssocIso c (toFunctor.obj m) d).hom

end BimoduleFunctor

section Transformation

variable (C D : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M N : Type u} [Category.{v} M] [Category.{v} N]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [MonoidalLeftAction C N] [MonoidalRightAction D N]

/-- A natural transformation `η : F ⟶ G` between functors that commute with a left
action of `C` and a right action of `D` is a bimodule transformation when it commutes
with the lineators: `δₗ F c m ≫ (c ⊴ₗ η m) = η (c ⊙ₗ m) ≫ δₗ G c m` for the left action
and `δᵣ F m d ≫ (η m ⊵ᵣ d) = η (m ⊙ᵣ d) ≫ δᵣ G m d` for the right action.

See more: dsps-dualizable-tensor-categories p.40 -/
def IsBimoduleTransformation {F G : M ⥤ N} [F.LeftLinear C] [F.RightLinear D]
    [G.LeftLinear C] [G.RightLinear D] (η : F ⟶ G) : Prop :=
  (∀ (c : C) (m : M), δₗ F c m ≫ (c ⊴ₗ η.app m) = η.app (c ⊙ₗ m) ≫ δₗ G c m) ∧
    ∀ (m : M) (d : D), δᵣ F m d ≫ (η.app m ⊵ᵣ d) = η.app (m ⊙ᵣ d) ≫ δᵣ G m d

end Transformation

namespace BimoduleFunctor

variable {k : Type w} [Field k]
variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M N : Type u}
  [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
  [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory C D N]

instance instLeftLinear (F : BimoduleFunctor k C D M N) : F.toFunctor.LeftLinear C :=
  F.leftLinear

instance instRightLinear (F : BimoduleFunctor k C D M N) : F.toFunctor.RightLinear D :=
  F.rightLinear

end BimoduleFunctor

end TensorCat
