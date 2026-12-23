/-
The complex of cut systems is simply connected.
-/
import Canon.Surface.CutSystem.Complex
import Canon.Surface.CutSystem.Proofs

/-!
# The complex of cut systems is simply connected

The theorem of Hatcher and Thurston, `Surface.CutSystem.isSimplyConnectedWith_cells`, is stated for
the graph of cut systems and its two-cells.  Here it is said of the complex that they make up.

## Main results

* `FurtherNotions.CutSystem.isSimplyConnectedWith_complex`
-/

namespace FurtherNotions.CutSystem

open Surface

/-- The complex of cut systems of a closed surface of genus at least one is connected and simply
connected. -/
theorem isSimplyConnectedWith_complex {X : Type*} [TopologicalSpace X] {g : ℕ}
    (hX : IsOfType X g 0 0) (hg : 1 ≤ g) :
    (complex X g).IsSimplyConnectedWith (complex X g).cells :=
  Surface.CutSystem.isSimplyConnectedWith_cells_proved hX hg

end FurtherNotions.CutSystem
