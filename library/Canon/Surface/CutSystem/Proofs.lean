/-
The complex of cut systems of Hatcher and Thurston: proofs.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Assembly
import Canon.Bridge.Proofs.Surface.CutSystem.Transport
import Canon.Bridge.Proofs.Surface.CutSystem.Transport.Basic
import Canon.Surface.CutSystem.Statements
import Canon.Bridge.Proofs.Surface.CutSystem.SimplyConnected

/-!
# The complex of cut systems is simply connected: proofs

## Main results

* `Surface.CutSystem.isSimplyConnectedWith_cells_proved`
-/

open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

/-- **Hatcher and Thurston.** On a closed connected orientable surface of genus `g ≥ 1` any two
cut systems are joined by simple moves, and the two-complex with cells along the triangles,
squares and pentagons is simply connected.

Route: as in Wajnryb's elementary proof, curves are simplified by surgery. A homeomorphism reduces
the theorem to a smooth standard surface
(`Surface.CutSystem.isSimplyConnectedWith_cells_of_homeomorph`), any two smooth systems are joined
by a path of moves (`Canon.CutVertex.exists_isPath`), a loop of moves is traced by a closed path of
smooth systems (`Canon.CutVertex.exists_isPath_trace`), and such paths are null-homotopic by
induction on the curves they keep (`Canon.CutVertex.isHomotopic`), as a cycle of curves near one
another is filled by triangles (`Canon.NonseparatingCurve.isTriangleHomotopic_isNear`).
Departure: Hatcher and Thurston read the moves and the relations off families of functions on the
surface, by Cerf's theory, which is not used. -/
theorem CutSystem.isSimplyConnectedWith_cells_proved (hS : IsOfType S g 0 0) (hg : 1 ≤ g) :
    SimpleGraph.IsSimplyConnectedWith (CutSystem.cells S g) := by
  obtain ⟨e⟩ := hS.nonempty_homeomorph_standardCollar
  obtain ⟨x⟩ := Canon.StandardSurface.nonempty_cutVertex g
  have : ConnectedSpace (Canon.StandardCollar.surface g).carrier :=
    inferInstanceAs (ConnectedSpace (Canon.HandlebodyProfile.Surface g))
  exact isSimplyConnectedWith_cells_of_homeomorph e
    (Canon.CutVertex.isSimplyConnectedWith_cells (Canon.StandardCollar.surface g).orientation x)

end Surface
