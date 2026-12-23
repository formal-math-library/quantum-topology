import Canon.CobordismGeneral.Generation.Proofs.Slots.CellSlots
import Canon.HigherCat.Cell

/-!
# The cell of an extremum is the cube

## Main results

* `TangleGeneral.Generation.cellIndex_eq_cubeIndex`
-/

open CobordismGeneral.Generation (cubeIndex)

namespace TangleGeneral.Generation

/-- The cell of an extremum has one interval in every direction. -/
theorem cellIndex_eq_cubeIndex (m : ℕ) :
    HigherCat.cellIndex (m + 2) (m + 2) = cubeIndex (m + 2) :=
  funext fun i ↦ if_pos i.2

end TangleGeneral.Generation
