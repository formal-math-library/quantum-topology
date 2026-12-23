import Canon.Cluster.Scattering.ClassicalConsistent
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# The dual lattice of fixed data

The monomials of a cluster algebra of skew-symmetrisable type have their exponents in the lattice
`M°`, which is the dual of a sublattice `N°` of `N` and contains the dual `M` of `N`.

## Main definition

* `Published3.Cluster.dualLattice`: the lattice `M°`.
-/

namespace Published3.Cluster

open _root_.Cluster

/-- The lattice `M° = Hom(N°, ℤ)` of fixed data with the multipliers `d`, where `N = ℤ ^ ι` has the
basis `e i` and `N° ⊆ N` the basis `d i • e i`. An element of `M°` is given by the numbers
`m i = D * ⟨e i, m⟩`, for the least common multiple `D` of the `d i`. These are integers, and the
families that occur are those for which the values `d i * m i / D` on the basis of `N°` are
integers.

See more: ghkk-canonical-bases-cluster p.17
Convention: the coordinates of `M_ℝ` are those of `Cluster.Wall` for `D = Cluster.multiplierLcm d`; for `d = 1` they are the coordinates in the basis dual to `e i`, and `M° = M = ℤ ^ ι`. -/
def dualLattice {ι : Type*} [Fintype ι] (d : ι → ℕ+) : AddSubgroup (ι → ℤ) where
  carrier := {m | IsMultiplierExponent d m}
  zero_mem' i := by simp
  add_mem' hm hm' i := by
    rw [Pi.add_apply, mul_add]
    exact dvd_add (hm i) (hm' i)
  neg_mem' hm i := by
    rw [Pi.neg_apply, mul_neg, dvd_neg]
    exact hm i

end Published3.Cluster
