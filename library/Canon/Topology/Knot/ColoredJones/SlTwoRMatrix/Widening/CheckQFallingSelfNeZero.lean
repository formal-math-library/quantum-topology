import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.Sanity

namespace QuantumSlTwo

/-- `{k}_k ≠ 0` for every integer `k ≥ 0`: each factor `{k - i}`, `i < k`, is a bracket at a
positive integer, which is not `0` by `QuantumSlTwo.Sanity.qBracket_ne_zero`.
Catalogue: qt-def-r-matrix-of-u-q-sl2-explicit-matrix-entries. -/
theorem qFalling_self_ne_zero (k : ℤ) (hk : 0 ≤ k) : qFalling k k ≠ 0 := by
  rw [qFalling, if_pos hk, Finset.prod_ne_zero_iff]
  intro i hi
  rw [Finset.mem_range] at hi
  have h := Sanity.qBracket_ne_zero (k.toNat - i) (by omega)
  rwa [Nat.cast_sub hi.le, Int.toNat_of_nonneg hk] at h

end QuantumSlTwo
