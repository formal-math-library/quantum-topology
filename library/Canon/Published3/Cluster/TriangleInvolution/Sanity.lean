/-
Tests of the mutation sequence of the involution of an `m`-triangulated triangle.

* Values: the sequence is empty for `m ≤ 2`, the single inner vertex for `m = 3`, and
  `(1, 2, 1), (2, 1, 1), (1, 1, 2), (1, 2, 1)` for `m = 4`.
* The rows consist of inner vertices, and the stage `i` has `i (i + 1) / 2` mutations.
* The permutation keeps each side and sends the inner vertex `(a, b, c)` to `(c, b, a)`.
* For `m = 3` and `m = 4` the mutations followed by the permutation are a cluster transformation of
  the quiver of the triangle to itself, its inner vertices being the exchangeable ones; without the
  permutation they are not.
-/
import Canon.Published3.Cluster.SeedTransformation
import Canon.Published3.Cluster.TriangleInvolution
import Mathlib.Data.Fintype.Basic

namespace Published3.TriangleInvolutionSanity

open Cluster TriangleInvolution

/-! ### Values -/

/-- Values.  There are no mutations for `m = 2`, one for `m = 3`, at the inner vertex, and four for
`m = 4`. -/
theorem mutations_values :
    mutations 2 = [] ∧ (mutations 3).map (fun p => (p.x, p.y, p.z)) = [(1, 1, 1)] ∧
      (mutations 4).map (fun p => (p.x, p.y, p.z)) =
        [(1, 2, 1), (2, 1, 1), (1, 1, 2), (1, 2, 1)] := by
  decide

/-- Values.  The rows of the triangle with `m = 5`, from the corner `B` downwards. -/
theorem row_values :
    (List.finRange 3).map (fun s => (row 5 s).map fun p => (p.x, p.y, p.z)) =
      [[(1, 3, 1)], [(2, 2, 1), (1, 2, 2)], [(3, 1, 1), (2, 1, 2), (1, 1, 3)]] := by
  decide

/-- Property.  The mutations are at inner vertices. -/
theorem pos_of_mem_mutations {m : ℕ} {p : TriangleVertex m} (h : p ∈ mutations m) :
    0 < p.x ∧ 0 < p.y ∧ 0 < p.z := by
  obtain ⟨s, -, hs⟩ := List.mem_flatMap.1 h
  obtain ⟨r, -, hr⟩ := List.mem_flatMap.1 hs
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hr
  have h1 := s.isLt
  have h2 := r.isLt
  have h3 := t.isLt
  simp only [Fin.val_castLE] at h3 ⊢
  omega

/-- Property.  The stage `i = s + 1` has `i (i + 1) / 2` mutations. -/
theorem length_stage (m : ℕ) (s : Fin (m - 2)) :
    2 * (stage m s).length = (s + 1) * (s + 2) := by
  have h : (stage m s).length = ∑ r ∈ Finset.range (s + 1), (r + 1) := by
    rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn, List.ofFn_eq_map]
    simp [stage, row, List.length_flatMap]
  rw [h, Finset.sum_add_distrib, mul_add, mul_comm 2, Finset.sum_range_id_mul_two]
  simp
  ring

/-- Property.  The permutation keeps each of the three sides of the triangle. -/
theorem permutation_sides {m : ℕ} (p : TriangleVertex m) :
    ((permutation m p).x = 0 ↔ p.x = 0) ∧ ((permutation m p).y = 0 ↔ p.y = 0) ∧
      ((permutation m p).z = 0 ↔ p.z = 0) := by
  have hx := p.x_lt
  have hy := p.y_lt
  have hz := p.z_lt
  have hs := p.sum_eq
  change ((sigma p).x = 0 ↔ _) ∧ ((sigma p).y = 0 ↔ _) ∧ ((sigma p).z = 0 ↔ _)
  unfold sigma
  split_ifs <;> simp_all <;> omega

/-- Value.  The inner vertex `(a, b, c)` goes to `(c, b, a)`. -/
theorem permutation_inner {m : ℕ} (p : TriangleVertex m) (h : 0 < p.x ∧ 0 < p.y ∧ 0 < p.z) :
    (permutation m p).x = p.z ∧ (permutation m p).y = p.y ∧ (permutation m p).z = p.x := by
  change (sigma p).x = _ ∧ (sigma p).y = _ ∧ (sigma p).z = _
  simp [sigma, h.1.ne', h.2.2.ne']

/-! ### The involution is a cluster transformation -/

/-- The exchangeable vertices of a triangle: the inner ones. -/
def inner (m : ℕ) : Set (TriangleVertex m) :=
  {p | 0 < p.x ∧ 0 < p.y ∧ 0 < p.z}

/-- The exchange matrix of the quiver of an `m`-triangulated triangle, with the arrows of weight
`1 / 2` along the sides left out; they join frozen vertices. -/
def exchange (m : ℕ) : Matrix (TriangleVertex m) (TriangleVertex m) ℤ :=
  Matrix.of fun p r => (triangleArrow p r - triangleArrow r p).tdiv 2

local instance (m : ℕ) : DecidablePred (· ∈ inner m) := fun p =>
  inferInstanceAs (Decidable (0 < p.x ∧ 0 < p.y ∧ 0 < p.z))

set_option backward.isDefEq.respectTransparency false in
/-- It can be decided whether mutations and a permutation form a cluster transformation. -/
local instance (m : ℕ) (ks : List (TriangleVertex m)) (σ : Equiv.Perm (TriangleVertex m)) :
    Decidable (IsSeedTransformation (inner m) (exchange m) (inner m) (exchange m) ks σ) := by
  unfold IsSeedTransformation
  infer_instance

/-- The involution of a triangle is a cluster transformation for `m = 3`: one mutation and the
reversal of the sides carry the quiver to itself.  Without the reversal they do not. -/
theorem isSeedTransformation_three :
    IsSeedTransformation (inner 3) (exchange 3) (inner 3) (exchange 3) (mutations 3)
        (permutation 3) ∧
      ¬ IsSeedTransformation (inner 3) (exchange 3) (inner 3) (exchange 3) (mutations 3)
        (Equiv.refl _) := by
  decide

/-- The involution of a triangle is a cluster transformation for `m = 4`: the four mutations and the
permutation carry the quiver to itself. -/
theorem isSeedTransformation_four :
    IsSeedTransformation (inner 4) (exchange 4) (inner 4) (exchange 4) (mutations 4)
      (permutation 4) := by
  decide +kernel

end Published3.TriangleInvolutionSanity
