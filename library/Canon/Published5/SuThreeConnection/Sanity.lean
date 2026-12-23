import Canon.Models.Published5.SuThreeCells
import Canon.Published5.SuThreeConnection
import Mathlib.Tactic

/-!
# Tests for the connection of the `SU(3)` subfactors

* The weights satisfy the Frobenius-Perron condition with eigenvalue `[3]`, and the cells satisfy
  Ocneanu's two equations.
* The Boltzmann weights are multiples of projections, and the connection is biunitary at every
  level. The square of the two paths through the vertex `(0, 0)` has as its value the twist of the
  vector representation, divided by `[3]`.
* At level `1` the graph is a cycle of length three with weights `1`.
* At level `4` the squared eigenvalue is the index of the `su(3)_4` subfactor, and the graph has
  its principal graph as a component.
* Non-examples: a triangle outside the graph has no cell, and the connection no longer is biunitary
  when the Boltzmann weights are left out.
-/

namespace Published5.SuThree.Sanity

open Complex SmallIndexSubfactors

/-- The cells of the two kinds of triangles, as in the source. -/
theorem cell_values {k a b : ℕ} (h : a + b + 1 ≤ k) :
    cell k (a, b) (a + 1, b) (a, b + 1) = √(quantum k (a + 1) * quantum k (a + 2) *
      quantum k (b + 1) * quantum k (b + 2) * quantum k (a + b + 2) * quantum k (a + b + 3)) /
      quantum k 2 ∧
    cell k (a + 1, b) (a, b + 1) (a + 1, b + 1) = √(quantum k (a + 1) * quantum k (a + 2) *
      quantum k (b + 1) * quantum k (b + 2) * quantum k (a + b + 3) * quantum k (a + b + 4)) /
      quantum k 2 := ⟨cell_up h, cell_down h⟩

/-- The quantum integers are the sums `q^(m-1) + q^(m-3) + ⋯ + q^(1-m)`: they satisfy the
recurrence, and they vanish at `k + 3`. -/
theorem quantum_values (k m : ℕ) : quantum k 0 = 0 ∧ quantum k 1 = 1 ∧
    quantum k 2 = 2 * Real.cos (Real.pi / (k + 3)) ∧
    quantum k (m + 2) = quantum k 2 * quantum k (m + 1) - quantum k m ∧ quantum k (k + 3) = 0 := by
  refine ⟨quantum_zero k, quantum_one k, ?_, ?_, quantum_top k⟩
  · rw [quantum, Nat.cast_ofNat, Real.sin_two_mul, mul_right_comm,
      mul_div_cancel_right₀ _ (sin_angle_pos k).ne']
  · rw [← quantum_add_two]
    ring

/-- The weights form an eigenvector of the graph, for the edges in either direction. -/
theorem frobenius_perron {k : ℕ} {v : ℕ × ℕ} (hv : v ∈ vertices k) :
    ∑ w ∈ vertices k with IsEdge v w, weight k w = quantum k 3 * weight k v ∧
    ∑ w ∈ vertices k with IsEdge w v, weight k w = quantum k 3 * weight k v := by
  rw [Finset.sum_filter, Finset.sum_filter]
  exact ⟨sum_weight_succ (mem_vertices.1 hv), sum_weight_pred (mem_vertices.1 hv)⟩

/-- Ocneanu's first equation. -/
theorem first_equation {k : ℕ} {v w : ℕ × ℕ} (hv : v ∈ vertices k) (hw : w ∈ vertices k)
    (h : IsEdge v w) :
    ∑ l ∈ vertices k, cell k v w l ^ 2 = quantum k 2 * weight k v * weight k w :=
  (sum_cell (mem_vertices.1 hv) (mem_vertices.1 hw) h).1

/-- Ocneanu's second equation. -/
theorem second_equation {k : ℕ} {i i' j j' : ℕ × ℕ} (hi : i ∈ vertices k) (hi' : i' ∈ vertices k)
    (hj : j ∈ vertices k) (hj' : j' ∈ vertices k) (h1 : IsEdge i j) (h2 : IsEdge i j')
    (h3 : IsEdge i' j) (h4 : IsEdge i' j') :
    ∑ l ∈ vertices k, cell k i j l * cell k i' j l * cell k i j' l * cell k i' j' l / weight k l =
      (if j = j' then weight k i * weight k i' * weight k j else 0) +
        if i = i' then weight k i * weight k j * weight k j' else 0 :=
  sum_cell_four (mem_vertices.1 hi) (mem_vertices.1 hi') (mem_vertices.1 hj) (mem_vertices.1 hj')
    h1 h2 h3 h4

/-- For fixed ends the Boltzmann weights are `[2]` times a projection. -/
theorem boltzmann_mul {k : ℕ} {u w : ℕ × ℕ} (hu : u ∈ vertices k) (hw : w ∈ vertices k)
    (v v' : ℕ × ℕ) : ∑ x ∈ vertices k, boltzmann k u v x w * boltzmann k u x v' w =
      quantum k 2 * boltzmann k u v v' w := by
  by_cases h : IsEdge w u
  · have hk := level_pos h (mem_vertices.1 hw) (mem_vertices.1 hu)
    have pu := weight_pos (mem_vertices.1 hu) hk
    have pw := weight_pos (mem_vertices.1 hw) hk
    have s1 := first_equation hw hu h
    simp only [cell_rotate k w u] at s1
    have e (x : ℕ × ℕ) : boltzmann k u v x w * boltzmann k u x v' w =
        cell k u v w * cell k u v' w / (weight k u * weight k w) ^ 2 * cell k u x w ^ 2 := by
      rw [boltzmann, boltzmann]
      ring
    simp only [e]
    rw [← Finset.mul_sum, s1, boltzmann]
    field_simp
  · have e (x y : ℕ × ℕ) : boltzmann k u x y w = 0 := by
      rw [boltzmann, cell_eq_zero fun h' => h h'.2.2, zero_mul, zero_div]
    simp [e]

/-- The connection is biunitary at every level. -/
theorem isBiunitary (k : ℕ) : (square k).IsBiunitary (connection k) := isBiunitary_connection k

/-- At level four the squared eigenvalue is the index of the `su(3)_4` subfactor: the root of
`x³ - 6x² + 5x - 1` that is greater than `5`. -/
theorem index_four :
    (quantum 4 3 ^ 2) ^ 3 - 6 * (quantum 4 3 ^ 2) ^ 2 + 5 * quantum 4 3 ^ 2 - 1 = 0 ∧
      5 < quantum 4 3 ^ 2 := by
  have h3 := quantum_three 4
  have h4 := quantum_add_two 4 2
  have h5 := quantum_add_two 4 3
  have h6 := quantum_add_two 4 4
  have h7 := quantum_add_two 4 5
  have h0 := quantum_top 4
  norm_num at h4 h5 h6 h7 h0
  have hm : quantum 4 3 ^ 3 - 2 * quantum 4 3 ^ 2 - quantum 4 3 + 1 = 0 := by
    have e4 : quantum 4 4 = quantum 4 2 * (quantum 4 3 - 1) := by linear_combination h4
    have e5 : quantum 4 5 = quantum 4 3 ^ 2 - quantum 4 3 - 1 := by
      linear_combination h5 + quantum 4 2 * e4 - (quantum 4 3 - 1) * h3
    have e6 : quantum 4 6 = quantum 4 2 * (quantum 4 3 ^ 2 - 2 * quantum 4 3) := by
      linear_combination h6 + quantum 4 2 * e5 - e4
    linear_combination h0 - h7 - quantum 4 2 * e6 + e5 + (quantum 4 3 ^ 2 - 2 * quantum 4 3) * h3
  have h1 : 1 < quantum 4 3 := by
    have hc : Real.cos (Real.pi / 4) < Real.cos (Real.pi / (4 + 3)) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_four] at hc
    have h2 := (quantum_values 4 0).2.2.1
    rw [Nat.cast_ofNat] at h2
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h2' : √2 < quantum 4 2 := by rw [h2]; linarith
    nlinarith [Real.sqrt_nonneg 2]
  have hp : (quantum 4 3 ^ 2) ^ 3 - 6 * (quantum 4 3 ^ 2) ^ 2 + 5 * quantum 4 3 ^ 2 - 1 = 0 := by
    linear_combination (quantum 4 3 ^ 3 + 2 * quantum 4 3 ^ 2 - quantum 4 3 - 1) * hm
  refine ⟨hp, ?_⟩
  by_contra h
  have h2 : 1 < quantum 4 3 ^ 2 := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans h2.le) (sub_nonneg.2 h2.le))
    (sub_nonneg.2 (not_lt.1 h))]

/-- The square of the two paths through the vertex `(0, 0)` has the twist `q^{8/3}` of the vector
representation as its value, divided by the dimension `[3]`. -/
theorem value_origin (k : ℕ) (u w v : vertices k) (hu : u.1 = (0, 1)) (hw : w.1 = (1, 0))
    (hv : v.1 = (0, 0)) :
    connection k u w v v = exp (8 * Real.pi * I / (3 * (k + 3))) / quantum k 3 := by
  have hk : 0 < k := by
    have := mem_vertices.1 u.2
    rw [hu] at this
    simpa [Nat.succ_le_iff] using this
  have p2 : quantum k 2 ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
  have p3 : quantum k 3 ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
  have hc : cell k (0, 1) (0, 0) (1, 0) * cell k (0, 1) (0, 0) (1, 0) =
      quantum k 2 * quantum k 3 := by
    rw [← pow_two, cell_rotate, cell_up_sq (a := 0) (b := 0) (by omega)]
    simp only [zero_add, quantum_one]
    field_simp
  have hb : boltzmann k u v v w = quantum k 2 / quantum k 3 := by
    rw [boltzmann, hu, hv, hw, hc]
    simp only [weight, zero_add, quantum_one, Nat.reduceAdd]
    field_simp
  have hq := root_sub_inv_ne_zero k
  have h2 := quantum_eq k 2
  have c3 : (quantum k 3 : ℂ) ≠ 0 := by exact_mod_cast p3
  have h3 : (quantum k 3 : ℂ) = (quantum k 2 : ℂ) ^ 2 - 1 := by exact_mod_cast quantum_three k
  have e1 : exp (2 * Real.pi * I / (3 * (k + 3))) =
      exp (-(Real.pi * I / (3 * (k + 3)))) * exp (Real.pi / (k + 3) * I) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  have e2 : exp (8 * Real.pi * I / (3 * (k + 3))) =
      exp (-(Real.pi * I / (3 * (k + 3)))) * exp (Real.pi / (k + 3) * I) ^ 3 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    field_simp
    ring
  have h0 := Complex.exp_ne_zero (Real.pi / (k + 3) * I)
  have h2' : (quantum k 2 : ℂ) = exp (Real.pi / (k + 3) * I) + (exp (Real.pi / (k + 3) * I))⁻¹ := by
    rw [h2, div_eq_iff hq]
    field_simp
    ring
  rw [connection_apply (isCell_iff.2 (by simp [IsEdge, hu, hv, hw])), if_pos rfl, hb, e1, e2,
    ofReal_div, eq_div_iff c3, sub_mul, mul_assoc _ ((quantum k 2 : ℂ) / _), div_mul_cancel₀ _ c3,
    h3, h2']
  field_simp
  ring

/-- The graph of level one is a cycle of length three. -/
theorem cycle_one : vertices 1 = {(0, 0), (1, 0), (0, 1)} ∧
    ∀ v ∈ vertices 1, ∀ w ∈ vertices 1, IsEdge v w ↔
      (v, w) ∈ ({((0, 0), (1, 0)), ((1, 0), (0, 1)), ((0, 1), (0, 0))} : Finset _) := by
  decide

/-- At level one all weights are `1`. -/
theorem weight_one (v : ℕ × ℕ) (hv : v ∈ vertices 1) : weight 1 v = 1 := by
  have h2 : quantum 1 2 ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
  have h3 : quantum 1 3 = 1 := by
    have := quantum_add_two 1 2
    have h4 := quantum_top 1
    have := quantum_three 1
    norm_num at *
    have h : quantum 1 2 * (quantum 1 3 - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h h2
    · linarith
  obtain ⟨a, b⟩ := v
  rw [mem_vertices] at hv
  simp only at hv
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 ∨ a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1 := by
    omega
  all_goals
    simp only [weight, zero_add, quantum_one, Nat.reduceAdd, h3]
    field_simp

/-- The vertices of triality `0` of the graph of level four, by their distance from `(0, 0)`. -/
def even : Fin 5 → ℕ × ℕ := ![(0, 0), (1, 1), (0, 3), (2, 2), (3, 0)]

/-- The vertices of triality `1` of the graph of level four, by their distance from `(0, 0)`. -/
def odd : Fin 5 → ℕ × ℕ := ![(1, 0), (0, 2), (2, 1), (1, 3), (4, 0)]

/-- The edges from triality `0` to triality `1` at level four form the principal graph of the
`su(3)_4` subfactor in the classification up to index `5 1/4`. -/
theorem principal_graph :
    (∀ v ∈ vertices 4, (v.1 + 2 * v.2) % 3 = 0 ↔ ∃ i, even i = v) ∧
    (∀ v ∈ vertices 4, (v.1 + 2 * v.2) % 3 = 1 ↔ ∃ i, odd i = v) ∧
    ∀ i j, IsEdge (even i) (odd j) ↔ (i, j) ∈ ({(0, 0), (1, 0), (1, 1), (1, 2), (2, 1), (3, 2),
      (4, 2), (2, 3), (3, 3), (4, 4)} : Finset (Fin 5 × Fin 5)) := by
  decide

/-- Non-example. A triangle of weights that are no vertices of the graph has no cell. -/
theorem cell_outside : cell 1 (1, 2) (2, 2) (2, 1) = 0 :=
  if_neg fun h => absurd h.1.1 (by decide)

/-- Non-example. Without the Boltzmann weights the values are not biunitary. -/
theorem not_isBiunitary : ¬ (square 4).IsBiunitary
    fun u w v' v => if (square 4).IsCell u w v' v ∧ v = v' then 1 else 0 := by
  intro h
  have p3 : quantum 4 3 ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
  have p2 : quantum 4 2 ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
  obtain ⟨v, hv⟩ : ∃ v : vertices 4, v.1 = (0, 0) := ⟨⟨_, mem_vertices.2 (by norm_num)⟩, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : vertices 4, u.1 = (0, 1) := ⟨⟨_, mem_vertices.2 (by norm_num)⟩, rfl⟩
  have huv : IsEdge u.1 v.1 := by simp [IsEdge, hu, hv]
  have hs := h.sum_U v v u u (decide_eq_true huv) (decide_eq_true huv) (decide_eq_true huv)
    (decide_eq_true huv)
  have e (w : vertices 4) : ((square 4).wU w : ℂ) *
      ((if (square 4).IsCell u w v v ∧ v = v then 1 else 0) *
      (starRingEnd ℂ) (if (square 4).IsCell u w v v ∧ v = v then 1 else 0)) =
      ((if IsEdge (0, 0) w.1 then weight 4 w else 0 : ℝ) : ℂ) := by
    have e0 : (square 4).IsCell u w v v ↔ IsEdge (0, 0) w.1 := by
      rw [isCell_iff, ← hv]
      exact ⟨fun h => h.2.1, fun h => ⟨huv, h, huv, h⟩⟩
    simp only [e0, and_true]
    split_ifs <;> simp [square]
  rw [Finset.sum_congr rfl fun w _ => e w, if_pos rfl, ← ofReal_sum,
    Finset.sum_coe_sort (vertices 4) (fun w => if IsEdge (0, 0) w then weight 4 w else 0),
    sum_weight_succ (by norm_num)] at hs
  have hs' := ofReal_injective hs
  simp only [square, hu, hv, weight, zero_add, quantum_one, Nat.reduceAdd] at hs'
  field_simp at hs'
  linarith [index_four.2]

end Published5.SuThree.Sanity
