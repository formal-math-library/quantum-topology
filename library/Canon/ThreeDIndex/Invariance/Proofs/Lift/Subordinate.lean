/-
The vertices of the lifts of a subordinate triangulation.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Efficient.Subordinate
import Canon.ThreeDIndex.Invariance.Proofs.Lift.Basic

/-!
# The development of a subordinate triangulation

The ideal vertices of the lifts of a triangulation subordinate to the canonical decomposition are
parabolic fixed points, so that it has a development on them.

## Main results

* `SpineCalculus.isParabolicFixedPoint_of_isFilled`
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra Hyperbolic
open scoped Manifold MatrixGroups

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}

/-- When the lifts fill the canonical cells, their ideal vertices are parabolic fixed points. -/
theorem isParabolicFixedPoint_of_isFilled {k : ℕ} {g : Fin k → SL(2, ℂ)} (hS : S.IsOriented)
    {v : T.Lift S → Fin 4 → OnePoint ℂ} (hfill : IsFilled v {P | S.IsCanonicalCell g P})
    (L : T.Lift S) (a : Fin 4) : IsParabolicFixedPoint S.Γ (v L a) := by
  rcases hfill.2.2 L with ⟨P, hP, hsub, -⟩ | ⟨P, hP, Q, -, -, -, l, hl, hL⟩
  · exact EpsteinPenner.isParabolicFixedPoint_of_mem_canonicalCell hS hP (hsub ⟨a, rfl⟩)
  · exact EpsteinPenner.isParabolicFixedPoint_of_mem_canonicalCell hS hP
      ((injective_and_range_subset_of_isLayered hl L hL).2 ⟨a, rfl⟩).1

end SpineCalculus

end
