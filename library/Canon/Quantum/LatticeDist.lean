import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Dist
import Mathlib.Data.ZMod.ValMinAbs

/-!
# The `ℓ∞` distance on finite lattices

The sites of a `D`-dimensional lattice of linear size `L` are the points of `(ℤ/Lℤ)^D`, for
periodic boundary conditions, or of `{0, …, L - 1}^D`, for open ones. The range of a check operator
or of a gate is measured by the diameter of its support in the `ℓ∞` distance.

## Main definitions

* `Quantum.torusDist`: the cyclic `ℓ∞` distance on `Fin D → ZMod L`.
* `Quantum.gridDist`: the `ℓ∞` distance on `Fin D → Fin L`.
-/

namespace Quantum

variable {D L : ℕ}

/-- The cyclic `ℓ∞` distance between two sites of the discrete torus `(ℤ/Lℤ)^D`: the largest, over
the `D` coordinates, of the distance between the two coordinates around the cycle of length `L`,
that is, of the least absolute value of an integer in the class of their difference modulo `L`.

See more: standard textbooks
Convention: for `L = 0` the torus is the lattice `ℤ^D` with its `ℓ∞` distance; for `D = 0` the distance is `0`. -/
def torusDist (a b : Fin D → ZMod L) : ℕ :=
  Finset.univ.sup fun i => (a i - b i).valMinAbs.natAbs

/-- The `ℓ∞` distance between two sites of the grid `{0, …, L - 1}^D` with open boundary: the
largest, over the `D` coordinates, of the absolute difference of the two coordinates.

See more: standard textbooks
Convention: the coordinates of a grid of linear size `L` run from `0` to `L - 1`; for `D = 0` the distance is `0`. -/
def gridDist (a b : Fin D → Fin L) : ℕ :=
  Finset.univ.sup fun i => Nat.dist (a i) (b i)

end Quantum
