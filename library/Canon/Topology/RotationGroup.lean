/-
The rotation group as a subgroup of the orthogonal group, with its inclusion.
-/
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix

/-!
# The rotation group

The rotation group `SO(n)` is the group of the real orthogonal matrices of size `n` and
determinant one. Here it is a subgroup of Mathlib's orthogonal group
`Matrix.orthogonalGroup (Fin n) ℝ`, so that it is a topological group with the topology of
the matrices and comes with its inclusion in `O(n)`, a continuous homomorphism. A
homomorphism to `O(n)` is what a structure on bordisms is given by, and for the inclusion of
`SO(n)` the structure is an orientation.

## Main definitions

* `Matrix.rotationGroup n`: the subgroup `SO(n)` of `O(n)`.
* `Matrix.rotationGroup.inclusion n`: the inclusion of `SO(n)` in `O(n)`.
-/

namespace Matrix

/-- The rotation group `SO(n)`, the special orthogonal group: the subgroup of the orthogonal
group `O(n)` of the matrices of determinant one, the kernel of the determinant on `O(n)`.

See more: lurie-classification-tft-cobordism-hypothesis p.46
See more: dsps-dualizable-tensor-categories p.18
Convention: a subgroup of Mathlib's Matrix.orthogonalGroup (Fin n) ℝ, with the group structure and the topology of a subgroup; its matrices are those of Mathlib's submonoid Matrix.specialOrthogonalGroup (Fin n) ℝ of all matrices; for n = 0 it is the trivial group. -/
def rotationGroup (n : ℕ) : Subgroup (orthogonalGroup (Fin n) ℝ) :=
  (detMonoidHom.comp (orthogonalGroup (Fin n) ℝ).subtype).ker

/-- The inclusion of the rotation group `SO(n)` in the orthogonal group `O(n)`, as a
continuous homomorphism of topological groups: a rotation goes to itself.

See more: lurie-classification-tft-cobordism-hypothesis p.46
See more: dsps-dualizable-tensor-categories p.18
Convention: the inclusion of a subgroup with the subspace topology, bundled as Mathlib's continuous monoid homomorphism. -/
def rotationGroup.inclusion (n : ℕ) : rotationGroup n →ₜ* orthogonalGroup (Fin n) ℝ :=
  ContinuousMonoidHom.mk (rotationGroup n).subtype continuous_subtype_val

end Matrix
