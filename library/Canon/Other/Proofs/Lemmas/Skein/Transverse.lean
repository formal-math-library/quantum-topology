import Canon.Other.Proofs.Skein.Curves
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Transverse curves on surfaces

On a surface two velocities span the tangent plane exactly when they are linearly independent.
-/

open scoped Manifold

namespace Canon.SimpleClosedCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

theorem isTransverse_iff_linearIndependent (hE : Module.finrank ℝ E = 2)
    {γ δ : SimpleClosedCurve I F} :
    γ.IsTransverse δ ↔
      ∀ s t, γ s = δ t → LinearIndependent ℝ ![γ.velocity s, δ.velocity t] := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  refine forall_congr' fun s => forall_congr' fun t => forall_congr' fun _ => ?_
  rw [← Matrix.range_cons_cons_empty (γ.velocity s) (δ.velocity t) ![]]
  exact ⟨fun h => linearIndependent_of_top_le_span_of_card_eq_finrank h.ge (by simp [hE]),
    fun h => h.span_eq_top_of_card_eq_finrank (by simp [hE])⟩

end Canon.SimpleClosedCurve
