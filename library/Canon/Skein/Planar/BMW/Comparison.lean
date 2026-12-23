import Canon.Skein.Planar.Presentation
import Canon.Topology.Knot.Braid.BirmanWenzl


noncomputable section

namespace PlanarAlgebra

namespace BMWPicture

/-- The strings of the `n`-box with an inner `2`-box in the columns `i` and `i + 1`, each as
`(disc, mark, disc, mark)`: disc `0` is the outer box, disc `1` the inner one, and marks are counted
clockwise from the upper left. A string from the outer box to the inner one joins marks of equal
parity, as the shading requires, so for odd `i` the inner box is turned by one click. -/
def boxAt (n i : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, i, 1, i % 2), (0, i + 1, 1, i % 2 + 1), (0, 2 * n - 2 - i, 1, i % 2 + 2),
    (0, 2 * n - 1 - i, 1, (i % 2 + 3) % 4)] ++
    ((List.range n).filter fun j => j != i && j != i + 1).map fun j => (0, j, 0, 2 * n - 1 - j)

def identity (n : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range n).map fun j => (0, j, 0, 2 * n - 1 - j)

end BMWPicture

variable {K : Type*} [Field K]

end PlanarAlgebra
