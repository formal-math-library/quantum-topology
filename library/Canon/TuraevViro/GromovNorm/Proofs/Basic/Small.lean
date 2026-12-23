/-
The empty manifold and the 3-sphere do not grow.
-/
import Canon.Lemmas.TuraevViro.ExponentialBound
import Canon.Lemmas.TuraevViro.FoldedTetrahedron.GrowthRate
import Canon.TuraevViro.GromovNorm.Proofs.Basic.Rate

/-!
# Manifolds of rate zero

A triangulation of the empty space has no tetrahedra, and every triangulation of the 3-sphere has
the upper growth rate of the folded tetrahedron, which is zero.

## Main results

* `TuraevViro.GluedTetrahedra.upperGrowthRate_le_zero_of_isEmpty`
* `TuraevViro.GluedTetrahedra.upperGrowthRate_eq_zero_of_sphere`
-/

noncomputable section

open Metric
open scoped Manifold

namespace TuraevViro.GluedTetrahedra

variable {M : Type} [TopologicalSpace M]

/-- A triangulation of the empty space has no tetrahedra, so it does not grow. -/
theorem upperGrowthRate_le_zero_of_isEmpty [IsEmpty M] (T : GluedTetrahedra M) :
    T.upperGrowthRate ≤ 0 := by
  have : IsEmpty T.Tet := ⟨fun t => isEmptyElim (T.homeo (Quot.mk _ ⟨t, fun _ => 1 / 4,
    ⟨⟨fun _ => by positivity, by simp⟩, fun _ _ => by norm_num⟩⟩))⟩
  simpa [Fintype.card_eq_zero] using T.upperGrowthRate_le_card_tet

/-- Every triangulation of the 3-sphere has upper growth rate zero. -/
theorem upperGrowthRate_eq_zero_of_sphere [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (B : Manifold3.BoundaryTori M 0)
    (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ)
    (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (T : GluedTetrahedra M) :
    T.upperGrowthRate = 0 :=
  (T.upperGrowthRate_eq_of_homeomorph B μ e _).trans FoldedTetrahedron.growthRates_eq_zero.1

end TuraevViro.GluedTetrahedra

end
