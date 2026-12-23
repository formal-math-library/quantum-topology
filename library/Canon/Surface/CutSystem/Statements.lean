/-
The complex of cut systems of Hatcher and Thurston: statements.
-/
import Canon.Surface.Basic
import Canon.Surface.CutSystem.MoveGraph

/-!
# The complex of cut systems is simply connected

* `Surface.CutSystem.isSimplyConnectedWith_cells`: the theorem of Hatcher and Thurston, for the
  triangles, squares and pentagons of Wajnryb.
-/

namespace Surface

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

/-- **Hatcher and Thurston.** On a closed connected orientable surface of genus `g ≥ 1` any two
cut systems are joined by simple moves, and the two-complex with cells along the triangles,
squares and pentagons is simply connected.

Catalogue: qt-thm-w-connectivity-and-simple-connectivity-of-the-hatc
First proved or stated (we believe): Hatcher–Thurston (1980), A presentation for the mapping class group of a closed orientable surface. -/
theorem CutSystem.isSimplyConnectedWith_cells (hS : IsOfType S g 0 0) (hg : 1 ≤ g) :
    SimpleGraph.IsSimplyConnectedWith (CutSystem.cells S g) := sorry

end Surface
