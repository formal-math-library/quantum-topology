import Canon.PrincipalGraph.Haagerup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the Haagerup pair of graphs

For each of the two graphs: the neighbours of the base vertex, the number of edges, the vertices
of degree three and the leaves, the distance of every vertex from the base vertex, the number of
closed walks at the base vertex, the first vertices as polynomials in the adjacency matrix
applied to the base vertex, the sign of the entries of these polynomials, the symmetries, and
the Perron–Frobenius weights, a positive eigenvector whose eigenvalue has square `(5 + √13) / 2`.
For the pair: the closed walks at the two base vertices are equally many, as they must be for the
principal and the dual principal graph of one subfactor.
-/

namespace PointedGraph

/-! ### The first graph -/

/-- The base vertex is a leaf: its only neighbour is the vertex `1`. -/
theorem haagerup_adj_base : ∀ v, haagerup.adj haagerup.base v = if v = 1 then 1 else 0 := by
  decide

/-- No two vertices are joined by more than one edge. -/
theorem haagerup_adj_le_one : ∀ v w, haagerup.adj v w ≤ 1 := by
  decide

/-- There are nine edges, each counted from both ends; with ten vertices and all of them joined
to the base vertex by walks, the graph is a tree. -/
theorem haagerup_sum_adj : ∑ v, ∑ w, haagerup.adj v w = 18 := by
  decide

/-- The centre `3` is the only vertex of degree three. -/
theorem haagerup_degree_eq_three_iff : ∀ v, ∑ w, haagerup.adj v w = 3 ↔ v = 3 := by
  decide

/-- The leaves are the far ends `0`, `6` and `9` of the three arms. -/
theorem haagerup_degree_eq_one_iff :
    ∀ v, ∑ w, haagerup.adj v w = 1 ↔ v = 0 ∨ v = 6 ∨ v = 9 := by
  decide

/-- The distances from the base vertex are `0, 1, 2, 3` along the first arm and `4, 5, 6` along
each of the other two: a walk of length `k < 8` from the base vertex to `v` exists exactly when
`k` is the distance of `v` plus an even number. In particular the graph has depth `6`, and up to
distance `3` it is a chain. -/
theorem haagerup_walk_base_ne_zero_iff : ∀ (k : Fin 8) (v : Fin 10),
    (Matrix.of haagerup.adj ^ k.val) haagerup.base v ≠ 0 ↔
      ∃ j : Fin 4, k.val = ![0, 1, 2, 3, 4, 5, 6, 4, 5, 6] v + 2 * j.val := by
  decide

/-- The numbers of closed walks of length `0, 2, 4, …, 14` at the base vertex. The first four are
Catalan numbers; the fifth is `15` and not the Catalan number `14`, because two vertices lie at
distance `4`. -/
theorem haagerup_closed_walks : ∀ k : Fin 8,
    (Matrix.of haagerup.adj ^ (2 * k.val)) haagerup.base haagerup.base =
      ![1, 1, 2, 5, 15, 52, 199, 807] k := by
  decide

/-- The vertices `2` and `3` are reached from the base vertex by the polynomials `x² - 1` and
`x³ - 2x` in the adjacency matrix, and `x⁴ - 3x² + 1` gives the sum of the vertices `4` and `7`,
as the source labels them. -/
theorem haagerup_chebyshev_base : ∀ w : Fin 10,
    (Matrix.of haagerup.adj ^ 2) 0 w = (if w = 0 then 1 else 0) + (if w = 2 then 1 else 0) ∧
    (Matrix.of haagerup.adj ^ 3) 0 w = 2 * haagerup.adj 0 w + (if w = 3 then 1 else 0) ∧
    (Matrix.of haagerup.adj ^ 4) 0 w + (if w = 0 then 1 else 0) =
      3 * (Matrix.of haagerup.adj ^ 2) 0 w + (if w = 4 then 1 else 0) +
        (if w = 7 then 1 else 0) := by
  decide

/-- The polynomials `x² - 1`, `x³ - 2x`, `x⁴ - 3x² + 1` and `x⁵ - 4x³ + 3x` in the adjacency
matrix have no negative entry. -/
theorem haagerup_chebyshev_nonneg : ∀ w v : Fin 10,
    0 ≤ ((Matrix.of fun v w => (haagerup.adj v w : ℤ)) ^ 2 - 1 :
      Matrix (Fin 10) (Fin 10) ℤ) v w ∧
    0 ≤ ((Matrix.of fun v w => (haagerup.adj v w : ℤ)) ^ 3 -
      2 • Matrix.of fun v w => (haagerup.adj v w : ℤ) : Matrix (Fin 10) (Fin 10) ℤ) v w ∧
    0 ≤ ((Matrix.of fun v w => (haagerup.adj v w : ℤ)) ^ 4 -
      3 • (Matrix.of fun v w => (haagerup.adj v w : ℤ)) ^ 2 + 1 :
      Matrix (Fin 10) (Fin 10) ℤ) v w ∧
    0 ≤ ((Matrix.of fun v w => (haagerup.adj v w : ℤ)) ^ 5 -
      4 • (Matrix.of fun v w => (haagerup.adj v w : ℤ)) ^ 3 +
      3 • Matrix.of fun v w => (haagerup.adj v w : ℤ) : Matrix (Fin 10) (Fin 10) ℤ) v w := by
  decide

/-- The rotation of the three arms is a symmetry of the graph: pointed at the far end `6` of the
second arm, it is isomorphic to the graph pointed at `0`. -/
theorem haagerup_isomorphic_base_six : haagerup.Isomorphic { haagerup with base := 6 } :=
  ⟨⟨![6, 5, 4, 3, 7, 8, 9, 2, 1, 0], ![9, 8, 7, 3, 2, 1, 0, 4, 5, 6], by decide, by decide⟩,
    by decide, by decide⟩

/-- Pointed at the centre, the graph is not isomorphic to the graph pointed at the end of an
arm. -/
theorem not_haagerup_isomorphic_base_three :
    ¬ haagerup.Isomorphic { haagerup with base := 3 } := by
  rintro ⟨e, hb, he⟩
  have hb' : e 0 = 3 := hb
  have he' : ∀ v w, haagerup.adj (e v) (e w) = haagerup.adj v w := he
  have h1 : ∑ w, haagerup.adj 3 (e w) = ∑ w, haagerup.adj 0 w :=
    Finset.sum_congr rfl fun w _ => by rw [← hb']; exact he' 0 w
  rw [e.sum_comp (haagerup.adj 3)] at h1
  exact absurd h1 (by decide)

/-- The graph is a centre with three arms of three edges each, pointed at the far end of an arm.
Here the centre is `none`, the vertex `some (i, j)` is the one at distance `j + 1` from the
centre on the arm `i`, and the base vertex is `some (0, 2)`. -/
theorem haagerup_isomorphic_three_arms :
    haagerup.Isomorphic
      (ofSimpleGraph
        (SimpleGraph.fromRel fun v w : Option (Fin 3 × Fin 3) =>
          v.elim false (fun p => w.elim (p.2 = 0) fun q => p.1 = q.1 ∧ p.2.val = q.2.val + 1)
            = true)
        (some (0, 2))) :=
  ⟨⟨![some (0, 2), some (0, 1), some (0, 0), none, some (1, 0), some (1, 1), some (1, 2),
        some (2, 0), some (2, 1), some (2, 2)],
      fun o => o.elim 3 fun p => ![![2, 1, 0], ![4, 5, 6], ![7, 8, 9]] p.1 p.2,
      by decide, by decide⟩, by decide, by decide⟩

/-- The Perron–Frobenius weights of the first graph for the eigenvalue `l`: the entries
`1, l, l² - 1, l³ - 2l` along each arm, read from the far end to the centre. -/
def haagerupWeight (l : ℝ) : Fin 10 → ℝ :=
  ![1, l, l ^ 2 - 1, l ^ 3 - 2 * l, l ^ 2 - 1, l, 1, l ^ 2 - 1, l, 1]

/-- If `l ^ 2 = (5 + √13) / 2`, the weights form an eigenvector of the adjacency matrix for the
eigenvalue `l`, with the entry `1` at the base vertex, and for `l > 0` all its entries are
positive: `(5 + √13) / 2` is the square of the norm of the graph. -/
theorem haagerup_adj_mul_weight (l : ℝ) (h : l ^ 2 = (5 + √13) / 2) :
    (∀ v, ∑ w, (haagerup.adj v w : ℝ) * haagerupWeight l w = l * haagerupWeight l v) ∧
      (0 < l → ∀ v, 0 < haagerupWeight l v) := by
  have key : ∀ v w, haagerup.adj v w =
      ![![0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
        ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 1, 0, 0, 1, 0, 0],
        ![0, 0, 0, 1, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
        ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 1, 0],
        ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0]] v w := by decide
  have h13 : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h4 : l ^ 4 = 5 * l ^ 2 - 3 := by
    have : l ^ 4 = (l ^ 2) ^ 2 := by ring
    rw [this, h]
    linear_combination (1 / 4 : ℝ) * h13
  refine ⟨fun v => ?_, fun hl => ?_⟩
  · simp only [key, haagerupWeight]
    fin_cases v <;> simp [Fin.sum_univ_succ] <;> linarith [h4]
  · have h3' : (3 : ℝ) < √13 := by
      rw [show (3 : ℝ) = √9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : 4 < l ^ 2 := by rw [h]; linarith
    have h3 : 0 < l ^ 3 - 2 * l := by nlinarith
    have h1 : 0 < l ^ 2 - 1 := by linarith
    intro v
    fin_cases v <;> first | exact hl | exact h1 | exact h3 | exact one_pos

/-! ### The second graph -/

/-- The base vertex is a leaf: its only neighbour is the vertex `1`. -/
theorem haagerupDual_adj_base :
    ∀ v, haagerupDual.adj haagerupDual.base v = if v = 1 then 1 else 0 := by
  decide

/-- No two vertices are joined by more than one edge. -/
theorem haagerupDual_adj_le_one : ∀ v w, haagerupDual.adj v w ≤ 1 := by
  decide

/-- There are seven edges, each counted from both ends; with eight vertices and all of them
joined to the base vertex by walks, the graph is a tree. -/
theorem haagerupDual_sum_adj : ∑ v, ∑ w, haagerupDual.adj v w = 14 := by
  decide

/-- The vertices of degree three are `3` and `4`. -/
theorem haagerupDual_degree_eq_three_iff :
    ∀ v, ∑ w, haagerupDual.adj v w = 3 ↔ v = 3 ∨ v = 4 := by
  decide

/-- The leaves are the base vertex and `5`, `6`, `7`. -/
theorem haagerupDual_degree_eq_one_iff :
    ∀ v, ∑ w, haagerupDual.adj v w = 1 ↔ v = 0 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by
  decide

/-- The leaf `5` hangs on `3`, and the leaves `6` and `7` hang on `4`. -/
theorem haagerupDual_adj_leaves :
    haagerupDual.adj 5 3 = 1 ∧ haagerupDual.adj 6 4 = 1 ∧ haagerupDual.adj 7 4 = 1 := by
  decide

/-- The distances from the base vertex are `0, 1, 2, 3, 4` along the path, `4` for the leaf `5`
and `5` for the leaves `6` and `7`: a walk of length `k < 8` from the base vertex to `v` exists
exactly when `k` is the distance of `v` plus an even number. In particular the graph has depth
`5`, one less than the first graph, and up to distance `3` it is a chain. -/
theorem haagerupDual_walk_base_ne_zero_iff : ∀ (k : Fin 8) (v : Fin 8),
    (Matrix.of haagerupDual.adj ^ k.val) haagerupDual.base v ≠ 0 ↔
      ∃ j : Fin 4, k.val = ![0, 1, 2, 3, 4, 4, 5, 5] v + 2 * j.val := by
  decide

/-- The vertices `2` and `3` are reached from the base vertex by the polynomials `x² - 1` and
`x³ - 2x` in the adjacency matrix, and `x⁴ - 3x² + 1` gives the sum of the vertices `4` and `5`,
as the source labels them. -/
theorem haagerupDual_chebyshev_base : ∀ w : Fin 8,
    (Matrix.of haagerupDual.adj ^ 2) 0 w =
      (if w = 0 then 1 else 0) + (if w = 2 then 1 else 0) ∧
    (Matrix.of haagerupDual.adj ^ 3) 0 w = 2 * haagerupDual.adj 0 w + (if w = 3 then 1 else 0) ∧
    (Matrix.of haagerupDual.adj ^ 4) 0 w + (if w = 0 then 1 else 0) =
      3 * (Matrix.of haagerupDual.adj ^ 2) 0 w + (if w = 4 then 1 else 0) +
        (if w = 5 then 1 else 0) := by
  decide

/-- The polynomials `x² - 1`, `x³ - 2x`, `x⁴ - 3x² + 1` and `x⁵ - 4x³ + 3x` in the adjacency
matrix have no negative entry. -/
theorem haagerupDual_chebyshev_nonneg : ∀ w v : Fin 8,
    0 ≤ ((Matrix.of fun v w => (haagerupDual.adj v w : ℤ)) ^ 2 - 1 :
      Matrix (Fin 8) (Fin 8) ℤ) v w ∧
    0 ≤ ((Matrix.of fun v w => (haagerupDual.adj v w : ℤ)) ^ 3 -
      2 • Matrix.of fun v w => (haagerupDual.adj v w : ℤ) : Matrix (Fin 8) (Fin 8) ℤ) v w ∧
    0 ≤ ((Matrix.of fun v w => (haagerupDual.adj v w : ℤ)) ^ 4 -
      3 • (Matrix.of fun v w => (haagerupDual.adj v w : ℤ)) ^ 2 + 1 :
      Matrix (Fin 8) (Fin 8) ℤ) v w ∧
    0 ≤ ((Matrix.of fun v w => (haagerupDual.adj v w : ℤ)) ^ 5 -
      4 • (Matrix.of fun v w => (haagerupDual.adj v w : ℤ)) ^ 3 +
      3 • Matrix.of fun v w => (haagerupDual.adj v w : ℤ) : Matrix (Fin 8) (Fin 8) ℤ) v w := by
  decide

/-- Exchanging the two leaves at `4` is a symmetry that fixes the base vertex, and it is the
only one besides the identity: a bijection that keeps the edge counts and the base vertex fixes
every vertex other than `6` and `7`. -/
theorem haagerupDual_isomorphic_self_apply (e : Fin 8 ≃ Fin 8) (hb : e 0 = 0)
    (he : ∀ v w, haagerupDual.adj (e v) (e w) = haagerupDual.adj v w) :
    ∀ v, v ≠ 6 → v ≠ 7 → e v = v := by
  have h1 : e 1 = 1 := by
    have := he 0 1
    rw [hb] at this
    generalize e 1 = x at this
    revert x; decide
  have h2 : e 2 = 2 := by
    have := he 1 2
    have h0 := e.injective.ne (show (2 : Fin 8) ≠ 0 by decide)
    rw [h1] at this
    rw [hb] at h0
    generalize e 2 = x at this h0
    revert x; decide
  have h3 : e 3 = 3 := by
    have := he 2 3
    have h0 := e.injective.ne (show (3 : Fin 8) ≠ 1 by decide)
    rw [h2] at this
    rw [h1] at h0
    generalize e 3 = x at this h0
    revert x; decide
  have h4 : e 4 = 4 := by
    have := he 3 4
    have h6 := he 4 6
    have h0 := e.injective.ne (show (4 : Fin 8) ≠ 2 by decide)
    have h0' := e.injective.ne (show (6 : Fin 8) ≠ 3 by decide)
    rw [h3] at this h0'
    rw [h2] at h0
    generalize e 4 = x at this h0 h6
    generalize e 6 = y at h6 h0'
    revert x y; decide
  have h5 : e 5 = 5 := by
    have := he 3 5
    have h0 := e.injective.ne (show (5 : Fin 8) ≠ 2 by decide)
    have h0' := e.injective.ne (show (5 : Fin 8) ≠ 4 by decide)
    rw [h3] at this
    rw [h2] at h0
    rw [h4] at h0'
    generalize e 5 = x at this h0 h0'
    revert x; decide
  intro v
  fin_cases v <;> simp_all

/-- The Perron–Frobenius weights of the second graph for the eigenvalue `l`: the entries
`1, l, l² - 1, l³ - 2l, l²` along the path, `l² - 2` at the leaf `5` and `l` at the leaves `6`
and `7`. -/
def haagerupDualWeight (l : ℝ) : Fin 8 → ℝ :=
  ![1, l, l ^ 2 - 1, l ^ 3 - 2 * l, l ^ 2, l ^ 2 - 2, l, l]

/-- If `l ^ 2 = (5 + √13) / 2`, the weights form an eigenvector of the adjacency matrix for the
eigenvalue `l`, with the entry `1` at the base vertex, and for `l > 0` all its entries are
positive. The eigenvalue is that of the first graph. -/
theorem haagerupDual_adj_mul_weight (l : ℝ) (h : l ^ 2 = (5 + √13) / 2) :
    (∀ v, ∑ w, (haagerupDual.adj v w : ℝ) * haagerupDualWeight l w =
        l * haagerupDualWeight l v) ∧
      (0 < l → ∀ v, 0 < haagerupDualWeight l v) := by
  have key : ∀ v w, haagerupDual.adj v w =
      ![![0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0, 0, 0],
        ![0, 0, 1, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 0, 0, 1, 1], ![0, 0, 0, 1, 0, 0, 0, 0],
        ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0]] v w := by decide
  have h13 : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h4 : l ^ 4 = 5 * l ^ 2 - 3 := by
    have : l ^ 4 = (l ^ 2) ^ 2 := by ring
    rw [this, h]
    linear_combination (1 / 4 : ℝ) * h13
  refine ⟨fun v => ?_, fun hl => ?_⟩
  · simp only [key, haagerupDualWeight]
    fin_cases v <;> simp [Fin.sum_univ_succ] <;> linarith [h4]
  · have h3' : (3 : ℝ) < √13 := by
      rw [show (3 : ℝ) = √9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : 4 < l ^ 2 := by rw [h]; linarith
    have h3 : 0 < l ^ 3 - 2 * l := by nlinarith
    have h1 : 0 < l ^ 2 - 1 := by linarith
    have h0 : 0 < l ^ 2 := by linarith
    have h5 : 0 < l ^ 2 - 2 := by linarith
    intro v
    fin_cases v <;>
      first | exact hl | exact h1 | exact h3 | exact one_pos | exact h0 | exact h5

/-! ### The pair -/

/-- At the two base vertices there are equally many closed walks of each length up to `14`, as
for the principal and the dual principal graph of one subfactor. -/
theorem haagerup_closed_walks_eq_haagerupDual : ∀ k : Fin 8,
    (Matrix.of haagerup.adj ^ (2 * k.val)) haagerup.base haagerup.base =
      (Matrix.of haagerupDual.adj ^ (2 * k.val)) haagerupDual.base haagerupDual.base := by
  decide

/-- The two graphs of the pair are not isomorphic: they have ten and eight vertices. -/
theorem not_haagerup_isomorphic_haagerupDual : ¬ haagerup.Isomorphic haagerupDual := by
  rintro ⟨e, -, -⟩
  exact absurd (Fintype.card_congr e) (by decide)

end PointedGraph
