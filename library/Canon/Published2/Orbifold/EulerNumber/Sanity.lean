import Canon.Published2.Orbifold.EulerNumber
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for the Euler number of an orbifold

The Euler numbers of the triangle orbifolds have the sign of the curvature, the number can be
computed from a cell division, it is multiplicative under covers and at most that of the surface.
-/

namespace Published2.Orbifold.EulerNumberSanity

/-- The triangle orbifolds `Δ(2, 3, 5)`, `Δ(2, 3, 6)` and `Δ(2, 3, 7)`, which are elliptic,
parabolic and hyperbolic. -/
theorem eulerNumber_triangles :
    eulerNumber 1 {2, 3, 5} 0 = 1 / 60 ∧ eulerNumber 1 {2, 3, 6} 0 = 0 ∧
      eulerNumber 1 {2, 3, 7} 0 = -1 / 84 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [eulerNumber]

/-- **Cells.**  A polygon with mirror sides consists of a cell with trivial group, an edge with a
group of order two for every side and a vertex with a group of order `2 n` for every corner of order
`n`; the Euler number is the alternating sum of the inverse orders. -/
theorem eulerNumber_polygon (n : Multiset ℕ) :
    eulerNumber 1 n 0 = 1 - n.card * (1 / 2) + (n.map fun i : ℕ => 1 / (2 * (i : ℚ))).sum := by
  have h : (n.map fun i : ℕ => 1 / (2 * (i : ℚ))) = n.map fun i : ℕ => 1 / 2 * (1 / (i : ℚ)) :=
    Multiset.map_congr rfl fun i _ => by ring
  rw [eulerNumber, h, Multiset.sum_map_mul_left, Multiset.sum_map_sub]
  simp
  ring

/-- **A double cover.**  The sphere with elliptic points is a double cover of the disc with corner
reflectors of the same orders, and has twice its Euler number. -/
theorem eulerNumber_double (n : Multiset ℕ) : eulerNumber 2 0 n = 2 * eulerNumber 1 n 0 := by
  simp [eulerNumber]
  ring

/-- **A cyclic cover.**  The sphere is a `k`-sheeted cover of its quotient by a rotation of order
`k`, the sphere with two elliptic points of order `k`. -/
theorem eulerNumber_sphere {k : ℕ} (hk : k ≠ 0) :
    eulerNumber 2 0 0 = k * eulerNumber 2 0 {k, k} := by
  simp [eulerNumber]
  field_simp
  ring

/-- The Euler number of an orbifold is at most the Euler characteristic of its surface. -/
theorem eulerNumber_le (χ : ℤ) (n m : Multiset ℕ) : eulerNumber χ n m ≤ χ := by
  have h (s : Multiset ℕ) : 0 ≤ (s.map fun i : ℕ => 1 - 1 / (i : ℚ)).sum :=
    Multiset.sum_nonneg fun x hx => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
      exact sub_nonneg.2 (by simpa using Nat.cast_inv_le_one i)
  rw [eulerNumber]
  linarith [h n, h m]

end Published2.Orbifold.EulerNumberSanity
