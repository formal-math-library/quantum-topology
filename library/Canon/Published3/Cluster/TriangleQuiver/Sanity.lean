/-
Tests for the quiver of an `m`-triangulated triangle.
-/
import Canon.Cluster.MTriangulationQuiver
import Canon.Cluster.TriangulationQuiver
import Canon.Published3.Cluster.CycleQuiver
import Canon.Published3.Cluster.TriangleQuiver
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for the two parts of the quiver of an `m`-triangulated triangle

* Both matrices are skew-symmetric.
* Together, with all three sides, they are the weighted quiver of Lê and Yu and the exchange matrix
  of Schrader and Shapiro, who draws the arrows the other way round.
* `m = 2`: the three vertices are the midpoints of the sides, joined by an oriented cycle of
  internal edges; no vertex follows another on a side.
* `m = 3`: the values at the centre and at the first side.
* The matrix of a side vanishes unless both vertices lie on the side.
-/

namespace Published3.TriangleQuiverSanity

open Surface

variable {m : ℕ}

/-- The matrix of the internal edges is skew-symmetric. -/
theorem transpose_triangleExchange : (triangleExchange m).transpose = -triangleExchange m := by
  ext v w
  simp only [triangleExchange, Surface.triangleExchange, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.neg_apply, ← Finset.sum_neg_distrib, neg_sub]

/-- The matrix of a side is skew-symmetric. -/
theorem transpose_sideExchange (k : Fin 3) :
    (sideExchange m k).transpose = -sideExchange m k := by
  ext v w
  simp only [sideExchange, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply, neg_sub]

/-- The internal edges, with the weight `2`, and the arrows along the three sides make up the
weighted quiver of Lê and Yu. -/
theorem triangleQuiver_eq (v w : SmallVertex m) :
    triangleQuiver v w = 2 * triangleExchange m v w + ∑ k, sideExchange m k v w := by
  simp only [triangleQuiver, triangleExchange, Surface.triangleExchange, sideExchange,
    Matrix.of_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ∀ a b : SmallVertex m, (if a.IsArrow k b then a.weight k else 0 : ℤ) =
      2 * (if a.IsArrow k b ∧ (a.1 (k + 2) : ℕ) ≠ 0 then 1 else 0) +
        if a.IsArrow k b ∧ (a.1 (k + 2) : ℕ) = 0 then 1 else 0 := fun a b => by
    by_cases h1 : a.IsArrow k b <;> by_cases h2 : (a.1 (k + 2) : ℕ) = 0 <;>
      simp [SmallVertex.weight, h1, h2]
  rw [h, h]
  ring

/-- An arrow of Lê and Yu is an arrow of Schrader and Shapiro in the opposite direction, with the
same weight. -/
theorem triangleArrow_eq_sum (p r : Cluster.TriangleVertex m) :
    Cluster.triangleArrow r p = ∑ k, if p.toSmallVertex.IsArrow k r.toSmallVertex then
      p.toSmallVertex.weight k else 0 := by
  have a0 : p.toSmallVertex.IsArrow 0 r.toSmallVertex ↔
      r.x + 1 = p.x ∧ r.z = p.z + 1 ∧ r.y = p.y := Iff.rfl
  have a1 : p.toSmallVertex.IsArrow 1 r.toSmallVertex ↔
      r.z + 1 = p.z ∧ r.y = p.y + 1 ∧ r.x = p.x := Iff.rfl
  have a2 : p.toSmallVertex.IsArrow 2 r.toSmallVertex ↔
      r.y + 1 = p.y ∧ r.x = p.x + 1 ∧ r.z = p.z := Iff.rfl
  have w0 : p.toSmallVertex.weight 0 = if p.y = 0 then 1 else 2 := rfl
  have w1 : p.toSmallVertex.weight 1 = if p.x = 0 then 1 else 2 := rfl
  have w2 : p.toSmallVertex.weight 2 = if p.z = 0 then 1 else 2 := rfl
  rw [Fin.sum_univ_three, Cluster.triangleArrow, w0, w1, w2]
  by_cases h0 : p.toSmallVertex.IsArrow 0 r.toSmallVertex
  · have e := a0.1 h0
    have n1 : ¬ p.toSmallVertex.IsArrow 1 r.toSmallVertex := by rw [a1]; omega
    have n2 : ¬ p.toSmallVertex.IsArrow 2 r.toSmallVertex := by rw [a2]; omega
    rw [if_pos (by omega), if_pos h0, if_neg n1, if_neg n2]
    split_ifs <;> omega
  by_cases h1 : p.toSmallVertex.IsArrow 1 r.toSmallVertex
  · have e := a1.1 h1
    have n2 : ¬ p.toSmallVertex.IsArrow 2 r.toSmallVertex := by rw [a2]; omega
    rw [if_pos (by omega), if_neg h0, if_pos h1, if_neg n2]
    split_ifs <;> omega
  by_cases h2 : p.toSmallVertex.IsArrow 2 r.toSmallVertex
  · have e := a2.1 h2
    rw [if_pos (by omega), if_neg h0, if_neg h1, if_pos h2]
    split_ifs <;> omega
  · rw [if_neg h0, if_neg h1, if_neg h2]
    rw [a0] at h0
    rw [a1] at h1
    rw [a2] at h2
    rw [if_neg (by omega)]
    rfl

/-- The internal edges and half of the arrows along the three sides make up the exchange matrix of
Schrader and Shapiro, with the opposite sign, as they draw all arrows in the opposite direction. -/
theorem cluster_triangleExchange_eq (p r : Cluster.TriangleVertex m) :
    Cluster.triangleExchange m p r =
      -(triangleExchange m p.toSmallVertex r.toSmallVertex +
        (∑ k, sideExchange m k p.toSmallVertex r.toSmallVertex : ℤ) / 2) := by
  have h : triangleQuiver p.toSmallVertex r.toSmallVertex =
      Cluster.triangleArrow r p - Cluster.triangleArrow p r := by
    rw [triangleArrow_eq_sum, triangleArrow_eq_sum, ← Finset.sum_sub_distrib]
    rfl
  have h' := triangleQuiver_eq p.toSmallVertex r.toSmallVertex
  rw [h] at h'
  have h' := congrArg (Int.cast : ℤ → ℚ) h'
  push_cast at h'
  simp only [Cluster.triangleExchange, Matrix.of_apply]
  push_cast
  linarith

/-- The vertex of the `2`-triangulation in the middle of the side `k`. -/
def midpoint (k : Fin 3) : SmallVertex 2 :=
  ⟨fun i => if i = k + 2 then 0 else 1, by revert k; decide⟩

/-- `m = 2`: the internal edges join the midpoints of the three sides in an oriented cycle, from
each side to the one before it. -/
theorem triangleExchange_midpoint (i j : Fin 3) :
    triangleExchange 2 (midpoint i) (midpoint j) = cycleQuiver 3 j i := by
  revert i j
  decide

/-- `m = 2`: there is only one vertex on a side, and no arrow along it. -/
theorem sideExchange_two (k : Fin 3) : sideExchange 2 k = 0 := by
  ext v w
  have h : ∀ (k : Fin 3) (v w : SmallVertex 2), ¬ (v.IsArrow k w ∧ (v.1 (k + 2) : ℕ) = 0) := by
    decide
  rw [sideExchange, Matrix.of_apply, if_neg (h k v w), if_neg (h k w v), sub_zero]
  rfl

/-- `m = 3`: an internal edge runs from the centre to the first vertex on the side `0`, and one from
the second vertex on that side to the centre.  The edge between these two lies on the side and is
not internal. -/
theorem triangleExchange_centre :
    triangleExchange 3 ⟨![1, 1, 1], rfl⟩ ⟨![2, 1, 0], rfl⟩ = 1 ∧
      triangleExchange 3 ⟨![1, 2, 0], rfl⟩ ⟨![1, 1, 1], rfl⟩ = 1 ∧
      triangleExchange 3 ⟨![2, 1, 0], rfl⟩ ⟨![1, 2, 0], rfl⟩ = 0 := by
  decide

/-- `m = 3`: the arrow along the side `0` runs from the vertex next to the corner `0` to the vertex
next to the corner `1`. -/
theorem sideExchange_three :
    sideExchange 3 0 ⟨![2, 1, 0], rfl⟩ ⟨![1, 2, 0], rfl⟩ = 1 ∧
      sideExchange 3 0 ⟨![1, 2, 0], rfl⟩ ⟨![2, 1, 0], rfl⟩ = -1 := by
  decide

/-- The matrix of the side `k` has the entry `0` unless both vertices lie on the side. -/
theorem sideExchange_eq_zero {k : Fin 3} {v w : SmallVertex m}
    (h : (v.1 (k + 2) : ℕ) ≠ 0 ∨ (w.1 (k + 2) : ℕ) ≠ 0) : sideExchange m k v w = 0 := by
  have h1 : ¬ (v.IsArrow k w ∧ (v.1 (k + 2) : ℕ) = 0) := fun ⟨⟨_, _, e⟩, e'⟩ => by omega
  have h2 : ¬ (w.IsArrow k v ∧ (w.1 (k + 2) : ℕ) = 0) := fun ⟨⟨_, _, e⟩, e'⟩ => by omega
  rw [sideExchange, Matrix.of_apply, if_neg h1, if_neg h2, sub_zero]

end Published3.TriangleQuiverSanity
