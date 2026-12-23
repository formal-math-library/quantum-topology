/-
Tests of the principal graphs of `su(3)`.
-/
import Canon.CategoryTheory.Monoidal.Fusion.RankFive
import Canon.Lemmas.Links2.SuThree.QuantumDimension
import Canon.PrincipalGraph.Norm
import Canon.PrincipalGraph.Norm.Sanity
import Canon.Published2.SuThree.PrincipalGraph

namespace Published2.SuThreeTest

open Published2.SuThree Real

/-- At level `4` there are ten vertices. -/
theorem card_vertex_four : Nat.card (Vertex 4) = 10 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- At level `4` five of the ten vertices are even, that is of triality `0`. -/
theorem card_even_vertex_four :
    Nat.card {l : Vertex 4 // (l.1.1.val + 2 * l.1.2.val) % 3 = 0} = 5 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- At level `1` the graph is the diagram `A₂`. -/
theorem principalGraph_one : (PointedGraph.dynkinTypeA 2).Isomorphic (principalGraph 1) := by
  refine ⟨Equiv.ofBijective (![⟨(0, 0), by decide⟩, ⟨(1, 0), by decide⟩] : Fin 2 → Vertex 1)
    (by decide), rfl, ?_⟩
  decide

/-- At level `2` the graph is the diagram `A₄`. -/
theorem principalGraph_two : (PointedGraph.dynkinTypeA 4).Isomorphic (principalGraph 2) := by
  refine ⟨Equiv.ofBijective (![⟨(0, 0), by decide⟩, ⟨(1, 0), by decide⟩, ⟨(1, 1), by decide⟩,
    ⟨(0, 2), by decide⟩] : Fin 4 → Vertex 2) (by decide), rfl, ?_⟩
  decide

/-- At level `3` the graph is the extended diagram of `E₆`. -/
theorem principalGraph_three : PointedGraph.affineDynkinE6.Isomorphic (principalGraph 3) := by
  refine ⟨Equiv.ofBijective (![⟨(0, 0), by decide⟩, ⟨(1, 0), by decide⟩, ⟨(1, 1), by decide⟩,
    ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(2, 1), by decide⟩, ⟨(3, 0), by decide⟩] :
      Fin 7 → Vertex 3) (by decide), rfl, ?_⟩
  decide

/-- At level `4` the graph is a hexagon with an arm of two edges at one corner and an arm of two
edges at the next corner but one. -/
theorem principalGraph_four (i j : Fin 10) :
    let label : Fin 10 → Vertex 4 := ![⟨(0, 0), by decide⟩, ⟨(1, 0), by decide⟩,
      ⟨(1, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(2, 1), by decide⟩, ⟨(0, 3), by decide⟩,
      ⟨(2, 2), by decide⟩, ⟨(3, 0), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(4, 0), by decide⟩]
    (principalGraph 4).adj (label i) (label j) =
      if (i.val, j.val) ∈ [(0, 1), (1, 2), (2, 3), (2, 4), (3, 5), (4, 6), (4, 7), (5, 8), (6, 8),
        (7, 9)] ∨ (j.val, i.val) ∈ [(0, 1), (1, 2), (2, 3), (2, 4), (3, 5), (4, 6), (4, 7), (5, 8),
        (6, 8), (7, 9)] then 1 else 0 := by
  revert i j
  decide

/-- Going from an even vertex to an odd one and back is the fusion with `V ⊗ V*`, the sum of the
trivial and the adjoint representation: the number of walks of two edges between even vertices of
the graph of level `4` is given by the fusion rules of the adjoint subcategory. -/
theorem sum_principalGraph_four_mul (i j : Fin 5) :
    let label : Fin 5 → Vertex 4 := ![⟨(0, 0), by decide⟩, ⟨(1, 1), by decide⟩, ⟨(2, 2), by decide⟩,
      ⟨(3, 0), by decide⟩, ⟨(0, 3), by decide⟩]
    ∑ v : Vertex 4, (principalGraph 4).adj (label i) v * (principalGraph 4).adj v (label j) =
      (if i = j then 1 else 0) + FusionTable.su3FourAdjoint 1 i j := by
  revert i j
  decide +kernel

/-- The norm of the graph is the quantum integer `[3]` at `exp (iπ / (k + 3))`. -/
theorem graphNorm_principalGraph (k : ℕ) :
    (principalGraph k).graphNorm = ENNReal.ofReal (1 + 2 * cos (2 * (π / (k + 3)))) :=
  have : Nonempty (Vertex k) := ⟨(principalGraph k).base⟩
  PointedGraph.graphNorm_eq_of_pos_eigenvector _
    (fun m : Vertex k => sineProduct k m.1.1.val m.1.2.val)
    (fun m => sineProduct_pos (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by exact_mod_cast m.2.1))
    sum_adj_mul_sineProduct

/-- At level `4` the square of the norm, the index of the subfactor, is a root of
`x³ - 6 x² + 5 x - 1`. -/
theorem index_principalGraph_four :
    let x := (principalGraph 4).graphNorm.toReal ^ 2
    x ^ 3 - 6 * x ^ 2 + 5 * x - 1 = 0 := by
  have h7 : (2 : ℝ) * (π / ((4 : ℕ) + 3)) = 2 * π / 7 := by push_cast; ring
  set c := cos (2 * π / 7) with hc
  have hc0 : 0 < c := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hc1 : c ≠ 1 := fun h => by
    have h1 := cos_lt_cos_of_nonneg_of_le_pi le_rfl (show 2 * π / 7 ≤ π by linarith [pi_pos])
      (show 0 < 2 * π / 7 by positivity)
    rw [cos_zero, ← hc, h] at h1
    exact lt_irrefl _ h1
  have h34 : cos (3 * (2 * π / 7)) = cos (2 * (2 * (2 * π / 7))) := by
    rw [← cos_two_pi_sub]
    congr 1
    ring
  rw [cos_three_mul, cos_two_mul, cos_two_mul, ← hc] at h34
  have hcub : 8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1 = 0 := by
    refine (mul_eq_zero.1 (show (c - 1) * (8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1) = 0 by
      linear_combination -h34)).resolve_left (sub_ne_zero.2 hc1)
  rw [graphNorm_principalGraph, h7, ← hc, ENNReal.toReal_ofReal (by linarith)]
  simp only
  have hd : (1 + 2 * c) ^ 3 - 2 * (1 + 2 * c) ^ 2 - (1 + 2 * c) + 1 = 0 := by
    linear_combination hcub
  linear_combination ((1 + 2 * c) ^ 3 + 2 * (1 + 2 * c) ^ 2 - (1 + 2 * c) - 1) * hd

/-- The quantum dimensions at level `3`, where the index is `4`, are the dimensions of the
binary tetrahedral group: `1, 2, 3` and so on. -/
theorem perronVector_principalGraph_three :
    PointedGraph.perronVector (principalGraph 3) (isConnected_principalGraph 3)
      ⟨(1, 1), by decide⟩ = 3 := by
  have h6 : (((3 : ℕ) : ℝ) + 3) = 6 := by norm_num
  rw [perronVector_principalGraph, h6]
  have h1 : (((1 : Fin 4).val : ℝ) + 1) * (π / 6) = π / 3 := by norm_num; ring
  have h2 : (((1 : Fin 4).val : ℝ) + (1 : Fin 4).val + 2) * (π / 6) = π - π / 3 := by norm_num; ring
  have h3 : 2 * (π / 6) = π / 3 := by ring
  simp only [h1, h2, h3, sin_pi_sub, sin_pi_div_three, sin_pi_div_six]
  have h : √3 ^ 2 = (3 : ℝ) := sq_sqrt (by norm_num)
  have h0 : √3 ≠ 0 := by positivity
  field_simp
  linear_combination h

end Published2.SuThreeTest
