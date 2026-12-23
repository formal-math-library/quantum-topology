import Canon.RepresentationTheory.GeometricLanglands.Foundations.WeaklyEquivariant
import Canon.RepresentationTheory.GeometricLanglands.Foundations.WeaklyEquivariant.Sanity

open Polynomial

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Foundations.WeaklyEquivariant

/-- On `Ω⁰ = O` of the de Rham model, translation by `1` sends `X` to `X + 1`.
Catalogue: rt-def-weakly-equivariant-complex. -/
theorem lineDeRhamEquivariant_act_X :
    DiffOpCat.lineDeRhamEquivariant.act (Multiplicative.ofAdd 1) 0 (fun _ => (X : ℚ[X])) =
      fun _ => X + 1 := by
  funext i
  change LieAlgebra.GKAction.lineTranslate (Multiplicative.ofAdd 1) X = X + 1
  rw [LieAlgebra.GKAction.lineTranslate_apply, X_comp, toAdd_ofAdd, map_one]

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Foundations.WeaklyEquivariant
