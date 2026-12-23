/-
Bimodule functors: the compatibility of the left and the right module structure.
-/
import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# The compatibility condition of bimodule functors

Let `C` act from the left and `D` from the right on the bimodule categories `M` and `N`. A functor
`F : M ⥤ N` that is a left `C`-module functor and a right `D`-module functor is a bimodule functor
if the two structures are compatible with the isomorphisms `(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)`.

* `Published2.BimoduleFunctor.IsCompatible C D F`: the compatibility condition.
-/

namespace Published2.BimoduleFunctor

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

universe v u

variable (C D : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} D] [MonoidalCategory D]
  {M N : Type u} [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M] [Category.{v} N] [MonoidalLeftAction C N] [MonoidalRightAction D N]
  [BimoduleCategory C D N]

/-- Let `F` be a functor between `C`–`D`-bimodule categories that is a left `C`-module functor, with
isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m`, and a right `D`-module functor, with isomorphisms
`F (m ⊙ᵣ d) ≅ F m ⊙ᵣ d`. It is a *bimodule functor* if the two structures are compatible: for all
`c`, `m` and `d` the two ways from `F ((c ⊙ₗ m) ⊙ᵣ d)` to `c ⊙ₗ (F m ⊙ᵣ d)` agree.

See more: dsps-dualizable-tensor-categories p.40
See more: brochier-jordan-snyder-dualizability p.26 -/
def IsCompatible (F : M ⥤ N) [F.LeftLinear C] [F.RightLinear D] : Prop :=
  ∀ (c : C) (m : M) (d : D),
    F.map (BimoduleCategory.middleAssocIso c m d).hom ≫ δₗ F c (m ⊙ᵣ d) ≫ c ⊴ₗ δᵣ F m d =
      δᵣ F (c ⊙ₗ m) d ≫ δₗ F c m ⊵ᵣ d ≫ (BimoduleCategory.middleAssocIso c (F.obj m) d).hom

end Published2.BimoduleFunctor
