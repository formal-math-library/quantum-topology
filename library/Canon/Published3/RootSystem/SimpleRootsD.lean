/-
The simple roots of type D in orthonormal coordinates.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The simple roots of type `D`

The root system of type `D_n` consists of the vectors `± ε_i ± ε_j`, `i ≠ j`, of the Euclidean space
`ℝⁿ` with its standard basis `ε_0, …, ε_(n-1)`.

## Main definitions

* `Published3.simpleRootD m i`: its `i`-th simple root, for `n = m + 2`.
-/

namespace Published3

/-- The simple roots of the root system of type `D_n`, `n = m + 2`, in orthonormal coordinates: the
vectors `ε_j - ε_(j+1)` for `j ≤ m`, and the vector `ε_m + ε_(m+1)` for the last index `m + 1`.

See more: kirillov-jr-lie-groups-lie-algebras p.128
Convention: indices are counted from zero, and `n ≥ 2`. -/
noncomputable def simpleRootD (m : ℕ) : Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2)) :=
  Fin.lastCases
    (EuclideanSpace.single (Fin.last m).castSucc 1 + EuclideanSpace.single (Fin.last (m + 1)) 1)
    fun j => EuclideanSpace.single j.castSucc 1 - EuclideanSpace.single j.succ 1

end Published3
