import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix

/-!
# The special unitary group is a topological group
-/

namespace Matrix

open Matrix

universe u v

variable {n : Type u} [Fintype n] [DecidableEq n] {R : Type v} [CommRing R] [StarRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R]

/-- The special unitary group, with the topology of matrices, is a topological group: inversion is
the conjugate transpose. -/
instance : IsTopologicalGroup (specialUnitaryGroup n R) where
  continuous_inv := continuous_induced_rng.2 continuous_subtype_val.star

end Matrix
