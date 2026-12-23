import Canon.CobordismGeneral.FramedFunctions.Proofs.RightInverse
import Canon.TangleGeneral.FramedFunctions.Proofs.Reading

/-!
# Tracked deformations into completed data

The deformation of a family of bordisms with frames and labels into completed data moves points
only by small moves of given coordinates, so inside any open set round the family.

## Main results

* `TangleGeneral.FramedFunctions.hasTrackedDeformations_isCompletedData`.
-/

open CobordismGeneral.FramedFunctions (IsCompletedData exists_deformation_isCompletedData_tracked)

namespace TangleGeneral.FramedFunctions

/-- Families with completed data over the boundary deform, tracked in the first `e` coordinates
and in any open set round them, to families with completed data. -/
theorem hasTrackedDeformations_isCompletedData (e n : ℕ) :
    HasTrackedDeformations e (IsCompletedData (n := n)) := by
  intro k b x U hN hU hxU hx
  obtain ⟨z, G, hGt, hG, hz⟩ := exists_deformation_isCompletedData_tracked x hN hU hxU hx
  exact ⟨z, G, hG, hGt, hz⟩

end TangleGeneral.FramedFunctions
