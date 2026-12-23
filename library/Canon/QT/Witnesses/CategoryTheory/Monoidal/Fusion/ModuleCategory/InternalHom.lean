import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom.Sanity
import Mathlib.Algebra.Category.FGModuleCat.Basic

open CategoryTheory MonoidalCategory

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom

/-- `Vec_ℚ = FGModuleCat ℚ` acting on itself by `⊗` has internal Homs: `X ↦ X ⊗ m` has the right
adjoint `- ⊗ m*` (the regular module category, EGNO Definition 7.9.2).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Lemma 7.9.4, eq. (7.26), `M = C`.
Catalogue: qt-def-internal-hom-of-a-module-category. -/
theorem vecHasInternalHom :
    MonoidalLeftAction.HasInternalHom (FGModuleCat ℚ) (FGModuleCat ℚ) :=
  MonoidalLeftAction.hasInternalHom_regular

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom
