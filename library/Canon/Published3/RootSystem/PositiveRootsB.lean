/-
The positive roots of type B in orthonormal coordinates.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The positive roots of type `B`

The root system of type `B_n`, of the Lie algebra `so(2n + 1)`, consists of the short roots `± ε_i`
and the long roots `± ε_i ± ε_j`, `i < j`, of the Euclidean space `ℝⁿ` with its standard basis
`ε_0, …, ε_(n-1)`.

## Main definitions

* `Published3.positiveRootsB n`: the set of the positive roots.
-/

namespace Published3

/-- The positive roots of the root system of type `B_n` in orthonormal coordinates: the short roots
`ε_i`, and the long roots `ε_i - ε_j` and `ε_i + ε_j` with `i < j`.

See more: kirillov-jr-lie-groups-lie-algebras p.125
See more: nrwz-higher-central-charges p.16
Convention: indices are counted from zero, and short roots have length `1`. -/
def positiveRootsB (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {α | ∃ i, α = EuclideanSpace.single i 1} ∪
    {α | ∃ i j, i < j ∧ (α = EuclideanSpace.single i 1 - EuclideanSpace.single j 1 ∨
      α = EuclideanSpace.single i 1 + EuclideanSpace.single j 1)}

end Published3
