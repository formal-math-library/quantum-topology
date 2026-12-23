import Canon.Other.Proofs.HigherCategory.TensorMorita.Bimodule
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear

/-!
# Cocontinuous bimodule functors

A bimodule functor between presentable bimodule categories is a 2-morphism of the Morita 3-category
when it preserves small colimits. These form a full subcategory of all bimodule functors, closed
under composites.
-/

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.TensModel

open Canon

universe w v u₁ u₂ u₃ u₄ u₅

variable (k : Type w) [CommRing k]
  (C : Type u₁) [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  (D : Type u₂) [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  (M : Type u₃) [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  (N : Type u₄) [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory k C D N]

/-- The bimodule functors whose underlying functor is cocontinuous linear. -/
def cocontinuousBimoduleFunctors : ObjectProperty (BimoduleFunctor k C D M N) :=
  fun F ↦ IsCocontinuousLinear k F.toFunctor

/-- The category of cocontinuous bimodule functors and all bimodule transformations. -/
abbrev BimHom := (cocontinuousBimoduleFunctors k C D M N).FullSubcategory

namespace BimHom

variable {k C D M N}

/-- The functor underlying a cocontinuous bimodule functor is cocontinuous linear. -/
theorem isCocontinuousLinear (F : BimHom k C D M N) : IsCocontinuousLinear k F.obj.toFunctor :=
  F.property

variable {P : Type u₅} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction D P] [BimoduleCategory k C D P]

/-- The composite of two cocontinuous bimodule functors, the first applied first. -/
def comp (F : BimHom k C D M N) (G : BimHom k C D N P) : BimHom k C D M P :=
  ⟨F.obj.comp G.obj, F.isCocontinuousLinear.comp G.isCocontinuousLinear⟩

end BimHom

end BraidedDualizability.TensModel
