import Canon.PrincipalGraph.AsaedaHaagerup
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
# Tests for the Asaeda–Haagerup pair of graphs

For each of the two graphs: the neighbours of the base vertex, the number of edges, the vertices
of degree three and the leaves, the distance of every vertex from the base vertex, the first
vertices as polynomials in the adjacency matrix applied to the base vertex, the sign of the
entries of these polynomials, the symmetries, and the Perron–Frobenius weights, a positive
eigenvector whose eigenvalue has square `(5 + √17) / 2`. For the pair: the closed walks at the
two base vertices are equally many, as they must be for the principal and the dual principal
graph of one subfactor, and this tells the second graph from its mirror image, which has the
same norm.
-/

namespace PointedGraph

/-! ### The first graph -/

/-- The base vertex is a leaf: its only neighbour is the vertex `1`. -/
theorem asaedaHaagerup_adj_base :
    ∀ v, asaedaHaagerup.adj asaedaHaagerup.base v = if v = 1 then 1 else 0 := by
  decide

/-- No two vertices are joined by more than one edge. -/
theorem asaedaHaagerup_adj_le_one : ∀ v w, asaedaHaagerup.adj v w ≤ 1 := by
  decide

/-- There are fourteen edges, each counted from both ends; with fifteen vertices and all of them
joined to the base vertex by walks, the graph is a tree. -/
theorem asaedaHaagerup_sum_adj : ∑ v, ∑ w, asaedaHaagerup.adj v w = 28 := by
  decide

/-- The vertices of degree three are the middle `5` of the long path and the vertex `12`. -/
theorem asaedaHaagerup_degree_eq_three_iff :
    ∀ v, ∑ w, asaedaHaagerup.adj v w = 3 ↔ v = 5 ∨ v = 12 := by
  decide

/-- The leaves are the two ends `0` and `10` of the long path and the vertices `13` and `14`. -/
theorem asaedaHaagerup_degree_eq_one_iff :
    ∀ v, ∑ w, asaedaHaagerup.adj v w = 1 ↔ v = 0 ∨ v = 10 ∨ v = 13 ∨ v = 14 := by
  decide

/-- The distances from the base vertex are `0, …, 10` along the long path, then `6, 7` for the
branch `11, 12` and `8` for the leaves `13` and `14`: a walk of length `k < 12` from the base
vertex to `v` exists exactly when `k` is the distance of `v` plus an even number. In particular
the graph has depth `10`, and up to distance `5` it is a chain. -/
theorem asaedaHaagerup_walk_base_ne_zero_iff : ∀ (k : Fin 12) (v : Fin 15),
    (Matrix.of asaedaHaagerup.adj ^ k.val) asaedaHaagerup.base v ≠ 0 ↔
      ∃ j : Fin 6, k.val = ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 6, 7, 8, 8] v + 2 * j.val := by
  decide

/-- The numbers of closed walks of length `0, 2, 4, …, 14` at the base vertex. The first six are
Catalan numbers; the seventh is `133` and not the Catalan number `132`, because two vertices lie
at distance `6`. -/
theorem asaedaHaagerup_closed_walks : ∀ k : Fin 8,
    (Matrix.of asaedaHaagerup.adj ^ (2 * k.val)) asaedaHaagerup.base asaedaHaagerup.base =
      ![1, 1, 2, 5, 14, 42, 133, 443] k := by
  decide

/-- The vertices `2, 3, 4, 5` are reached from the base vertex by the polynomials
`x² - 1`, `x³ - 2x`, `x⁴ - 3x² + 1` and `x⁵ - 4x³ + 3x` in the adjacency matrix, as the source
labels them. -/
theorem asaedaHaagerup_chebyshev_base : ∀ w : Fin 15,
    (Matrix.of asaedaHaagerup.adj ^ 2) 0 w = (if w = 0 then 1 else 0) + (if w = 2 then 1 else 0) ∧
    (Matrix.of asaedaHaagerup.adj ^ 3) 0 w =
      2 * asaedaHaagerup.adj 0 w + (if w = 3 then 1 else 0) ∧
    (Matrix.of asaedaHaagerup.adj ^ 4) 0 w + (if w = 0 then 1 else 0) =
      3 * (Matrix.of asaedaHaagerup.adj ^ 2) 0 w + (if w = 4 then 1 else 0) ∧
    (Matrix.of asaedaHaagerup.adj ^ 5) 0 w + 3 * asaedaHaagerup.adj 0 w =
      4 * (Matrix.of asaedaHaagerup.adj ^ 3) 0 w + (if w = 5 then 1 else 0) := by
  decide

/-- The polynomials `x² - 1`, `x³ - 2x`, `x⁴ - 3x² + 1` and `x⁵ - 4x³ + 3x` in the adjacency
matrix have no negative entry. -/
theorem asaedaHaagerup_chebyshev_nonneg : ∀ w v : Fin 15,
    0 ≤ ((Matrix.of fun v w => (asaedaHaagerup.adj v w : ℤ)) ^ 2 - 1 :
      Matrix (Fin 15) (Fin 15) ℤ) v w ∧
    0 ≤ ((Matrix.of fun v w => (asaedaHaagerup.adj v w : ℤ)) ^ 3 -
      2 • Matrix.of fun v w => (asaedaHaagerup.adj v w : ℤ) : Matrix (Fin 15) (Fin 15) ℤ) v w ∧
    0 ≤ ((Matrix.of fun v w => (asaedaHaagerup.adj v w : ℤ)) ^ 4 -
      3 • (Matrix.of fun v w => (asaedaHaagerup.adj v w : ℤ)) ^ 2 + 1 :
      Matrix (Fin 15) (Fin 15) ℤ) v w ∧
    0 ≤ ((Matrix.of fun v w => (asaedaHaagerup.adj v w : ℤ)) ^ 5 -
      4 • (Matrix.of fun v w => (asaedaHaagerup.adj v w : ℤ)) ^ 3 +
      3 • Matrix.of fun v w => (asaedaHaagerup.adj v w : ℤ) : Matrix (Fin 15) (Fin 15) ℤ) v w := by
  decide

/-- The reflection of the long path, which exchanges the leaves `13` and `14`, is a symmetry of
the graph: pointed at the other end `10` of the long path, it is isomorphic to the graph pointed
at `0`. -/
theorem asaedaHaagerup_isomorphic_base_ten :
    asaedaHaagerup.Isomorphic { asaedaHaagerup with base := 10 } :=
  ⟨⟨![10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 12, 14, 13],
      ![10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 12, 14, 13], by decide, by decide⟩,
    by decide, by decide⟩

/-- Pointed at the leaf `13`, the graph is not isomorphic to the graph pointed at `0`: the
neighbour of `13` has degree three and the neighbour of `0` has degree two. -/
theorem not_asaedaHaagerup_isomorphic_base_thirteen :
    ¬ asaedaHaagerup.Isomorphic { asaedaHaagerup with base := 13 } := by
  rintro ⟨e, hb, he⟩
  have hb' : e 0 = 13 := hb
  have he' : ∀ v w, asaedaHaagerup.adj (e v) (e w) = asaedaHaagerup.adj v w := he
  have h1 : e 1 = 12 := by
    have := he' 0 1
    rw [hb'] at this
    generalize e 1 = x at this
    revert x; decide
  have h2 : ∑ w, asaedaHaagerup.adj 12 (e w) = ∑ w, asaedaHaagerup.adj 1 w :=
    Finset.sum_congr rfl fun w _ => by rw [← h1]; exact he' 1 w
  rw [e.sum_comp (asaedaHaagerup.adj 12)] at h2
  exact absurd h2 (by decide)

/-- The Perron–Frobenius weights of the first graph for the eigenvalue `l`: the entries
`1, l, l² - 1, l³ - 2l, 2l² - 1, l³ + l` from either end of the long path to its middle,
`2l², l³ - l` on the branch and `l² - 1` at the leaves `13` and `14`. -/
def asaedaHaagerupWeight (l : ℝ) : Fin 15 → ℝ :=
  ![1, l, l ^ 2 - 1, l ^ 3 - 2 * l, 2 * l ^ 2 - 1, l ^ 3 + l, 2 * l ^ 2 - 1, l ^ 3 - 2 * l,
    l ^ 2 - 1, l, 1, 2 * l ^ 2, l ^ 3 - l, l ^ 2 - 1, l ^ 2 - 1]

/-- If `l ^ 2 = (5 + √17) / 2`, the weights form an eigenvector of the adjacency matrix for the
eigenvalue `l`, with the entry `1` at the base vertex, and for `l > 0` all its entries are
positive: `(5 + √17) / 2` is the square of the norm of the graph. -/
theorem asaedaHaagerup_adj_mul_weight (l : ℝ) (h : l ^ 2 = (5 + √17) / 2) :
    (∀ v, ∑ w, (asaedaHaagerup.adj v w : ℝ) * asaedaHaagerupWeight l w =
        l * asaedaHaagerupWeight l v) ∧
      (0 < l → ∀ v, 0 < asaedaHaagerupWeight l v) := by
  have key : ∀ v w, asaedaHaagerup.adj v w =
      ![![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0],
        ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]] v w := by
    decide
  have h17 : √17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h4 : l ^ 4 = 5 * l ^ 2 - 2 := by
    have : l ^ 4 = (l ^ 2) ^ 2 := by ring
    rw [this, h]
    linear_combination (1 / 4 : ℝ) * h17
  refine ⟨fun v => ?_, fun hl => ?_⟩
  · simp only [key, asaedaHaagerupWeight]
    fin_cases v <;> simp [Fin.sum_univ_succ] <;> linarith [h4]
  · have h4' : (4 : ℝ) < √17 := by
      rw [show (4 : ℝ) = √16 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : 4 < l ^ 2 := by rw [h]; linarith
    have h3 : 0 < l ^ 3 - 2 * l := by nlinarith
    have h1 : 0 < l ^ 2 - 1 := by linarith
    have h5 : 0 < 2 * l ^ 2 - 1 := by linarith
    have h6 : 0 < l ^ 3 + l := by positivity
    have h7 : 0 < 2 * l ^ 2 := by positivity
    have h8 : 0 < l ^ 3 - l := by nlinarith
    intro v
    fin_cases v
    all_goals first
      | exact hl | exact h1 | exact h3 | exact one_pos
      | exact h5 | exact h6 | exact h7 | exact h8

/-! ### The second graph -/

/-- The base vertex is a leaf: its only neighbour is the vertex `1`. -/
theorem asaedaHaagerupDual_adj_base :
    ∀ v, asaedaHaagerupDual.adj asaedaHaagerupDual.base v = if v = 1 then 1 else 0 := by
  decide

/-- No two vertices are joined by more than one edge. -/
theorem asaedaHaagerupDual_adj_le_one : ∀ v w, asaedaHaagerupDual.adj v w ≤ 1 := by
  decide

/-- There are eleven edges, each counted from both ends; with twelve vertices and all of them
joined to the base vertex by walks, the graph is a tree. -/
theorem asaedaHaagerupDual_sum_adj : ∑ v, ∑ w, asaedaHaagerupDual.adj v w = 22 := by
  decide

/-- The vertices of degree three are `5` and `6`. -/
theorem asaedaHaagerupDual_degree_eq_three_iff :
    ∀ v, ∑ w, asaedaHaagerupDual.adj v w = 3 ↔ v = 5 ∨ v = 6 := by
  decide

/-- The leaves are the two ends `0` and `9` of the path and the vertices `10` and `11`. -/
theorem asaedaHaagerupDual_degree_eq_one_iff :
    ∀ v, ∑ w, asaedaHaagerupDual.adj v w = 1 ↔ v = 0 ∨ v = 9 ∨ v = 10 ∨ v = 11 := by
  decide

/-- The leaf `10` hangs on `5` and the leaf `11` hangs on `6`. -/
theorem asaedaHaagerupDual_adj_leaves :
    asaedaHaagerupDual.adj 10 5 = 1 ∧ asaedaHaagerupDual.adj 11 6 = 1 := by
  decide

/-- The distances from the base vertex are `0, …, 9` along the path, `6` for the leaf `10` and
`7` for the leaf `11`: a walk of length `k < 12` from the base vertex to `v` exists exactly when
`k` is the distance of `v` plus an even number. In particular the graph has depth `9`, one less
than the first graph, and up to distance `5` it is a chain. -/
theorem asaedaHaagerupDual_walk_base_ne_zero_iff : ∀ (k : Fin 12) (v : Fin 12),
    (Matrix.of asaedaHaagerupDual.adj ^ k.val) asaedaHaagerupDual.base v ≠ 0 ↔
      ∃ j : Fin 6, k.val = ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 6, 7] v + 2 * j.val := by
  decide

/-- The vertices `2, 3, 4, 5` are reached from the base vertex by the polynomials
`x² - 1`, `x³ - 2x`, `x⁴ - 3x² + 1` and `x⁵ - 4x³ + 3x` in the adjacency matrix, as in the first
graph. -/
theorem asaedaHaagerupDual_chebyshev_base : ∀ w : Fin 12,
    (Matrix.of asaedaHaagerupDual.adj ^ 2) 0 w =
      (if w = 0 then 1 else 0) + (if w = 2 then 1 else 0) ∧
    (Matrix.of asaedaHaagerupDual.adj ^ 3) 0 w =
      2 * asaedaHaagerupDual.adj 0 w + (if w = 3 then 1 else 0) ∧
    (Matrix.of asaedaHaagerupDual.adj ^ 4) 0 w + (if w = 0 then 1 else 0) =
      3 * (Matrix.of asaedaHaagerupDual.adj ^ 2) 0 w + (if w = 4 then 1 else 0) ∧
    (Matrix.of asaedaHaagerupDual.adj ^ 5) 0 w + 3 * asaedaHaagerupDual.adj 0 w =
      4 * (Matrix.of asaedaHaagerupDual.adj ^ 3) 0 w + (if w = 5 then 1 else 0) := by
  decide

/-- The polynomials `x² - 1`, `x³ - 2x`, `x⁴ - 3x² + 1` and `x⁵ - 4x³ + 3x` in the adjacency
matrix have no negative entry. -/
theorem asaedaHaagerupDual_chebyshev_nonneg : ∀ w v : Fin 12,
    0 ≤ ((Matrix.of fun v w => (asaedaHaagerupDual.adj v w : ℤ)) ^ 2 - 1 :
      Matrix (Fin 12) (Fin 12) ℤ) v w ∧
    0 ≤ ((Matrix.of fun v w => (asaedaHaagerupDual.adj v w : ℤ)) ^ 3 -
      2 • Matrix.of fun v w => (asaedaHaagerupDual.adj v w : ℤ) :
      Matrix (Fin 12) (Fin 12) ℤ) v w ∧
    0 ≤ ((Matrix.of fun v w => (asaedaHaagerupDual.adj v w : ℤ)) ^ 4 -
      3 • (Matrix.of fun v w => (asaedaHaagerupDual.adj v w : ℤ)) ^ 2 + 1 :
      Matrix (Fin 12) (Fin 12) ℤ) v w ∧
    0 ≤ ((Matrix.of fun v w => (asaedaHaagerupDual.adj v w : ℤ)) ^ 5 -
      4 • (Matrix.of fun v w => (asaedaHaagerupDual.adj v w : ℤ)) ^ 3 +
      3 • Matrix.of fun v w => (asaedaHaagerupDual.adj v w : ℤ) :
      Matrix (Fin 12) (Fin 12) ℤ) v w := by
  decide

/-- The Perron–Frobenius weights of the second graph for the eigenvalue `l`: the entries
`1, l, l² - 1, l³ - 2l, 2l² - 1, l³ + l, 3l² - 2, l³ - l, l², l` along the path, `l² + 1` at the
leaf `10` and `l³ - 2l` at the leaf `11`. -/
def asaedaHaagerupDualWeight (l : ℝ) : Fin 12 → ℝ :=
  ![1, l, l ^ 2 - 1, l ^ 3 - 2 * l, 2 * l ^ 2 - 1, l ^ 3 + l, 3 * l ^ 2 - 2, l ^ 3 - l, l ^ 2, l,
    l ^ 2 + 1, l ^ 3 - 2 * l]

/-- If `l ^ 2 = (5 + √17) / 2`, the weights form an eigenvector of the adjacency matrix for the
eigenvalue `l`, with the entry `1` at the base vertex, and for `l > 0` all its entries are
positive. The eigenvalue is that of the first graph. -/
theorem asaedaHaagerupDual_adj_mul_weight (l : ℝ) (h : l ^ 2 = (5 + √17) / 2) :
    (∀ v, ∑ w, (asaedaHaagerupDual.adj v w : ℝ) * asaedaHaagerupDualWeight l w =
        l * asaedaHaagerupDualWeight l v) ∧
      (0 < l → ∀ v, 0 < asaedaHaagerupDualWeight l v) := by
  have key : ∀ v w, asaedaHaagerupDual.adj v w =
      ![![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0],
        ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
        ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]] v w := by
    decide
  have h17 : √17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h4 : l ^ 4 = 5 * l ^ 2 - 2 := by
    have : l ^ 4 = (l ^ 2) ^ 2 := by ring
    rw [this, h]
    linear_combination (1 / 4 : ℝ) * h17
  refine ⟨fun v => ?_, fun hl => ?_⟩
  · simp only [key, asaedaHaagerupDualWeight]
    fin_cases v <;> simp [Fin.sum_univ_succ] <;> linarith [h4]
  · have h4' : (4 : ℝ) < √17 := by
      rw [show (4 : ℝ) = √16 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : 4 < l ^ 2 := by rw [h]; linarith
    have h3 : 0 < l ^ 3 - 2 * l := by nlinarith
    have h1 : 0 < l ^ 2 - 1 := by linarith
    have h5 : 0 < 2 * l ^ 2 - 1 := by linarith
    have h6 : 0 < l ^ 3 + l := by positivity
    have h7 : 0 < 3 * l ^ 2 - 2 := by linarith
    have h8 : 0 < l ^ 3 - l := by nlinarith
    have h9 : 0 < l ^ 2 := by positivity
    have h10 : 0 < l ^ 2 + 1 := by positivity
    intro v
    fin_cases v
    all_goals first
      | exact hl | exact h1 | exact h3 | exact one_pos | exact h5
      | exact h6 | exact h7 | exact h8 | exact h9 | exact h10

/-! ### The pair -/

/-- At the two base vertices there are equally many closed walks of each length up to `14`, as
for the principal and the dual principal graph of one subfactor. -/
theorem asaedaHaagerup_closed_walks_eq_asaedaHaagerupDual : ∀ k : Fin 8,
    (Matrix.of asaedaHaagerup.adj ^ (2 * k.val)) asaedaHaagerup.base asaedaHaagerup.base =
      (Matrix.of asaedaHaagerupDual.adj ^ (2 * k.val))
        asaedaHaagerupDual.base asaedaHaagerupDual.base := by
  decide

/-- Pointed at the other end `9` of its path, the second graph has `15` closed walks of length
`8` at the base vertex, and not `14`: the mirror image of the second graph, with the leaves at
distances `4` and `5` from the base vertex, cannot be paired with the first graph, although it
has the same norm. -/
theorem asaedaHaagerupDual_closed_walks_base_nine :
    (Matrix.of asaedaHaagerupDual.adj ^ 8) 9 9 = 15 ∧
      (Matrix.of asaedaHaagerupDual.adj ^ 8) 0 0 = 14 := by
  decide

/-- Pointed at the other end `9` of its path, the second graph is not isomorphic to itself
pointed at `0`. -/
theorem not_asaedaHaagerupDual_isomorphic_base_nine :
    ¬ asaedaHaagerupDual.Isomorphic { asaedaHaagerupDual with base := 9 } := by
  rintro ⟨e, hb, he⟩
  have hb' : e 0 = 9 := hb
  have he' : ∀ v w, asaedaHaagerupDual.adj (e v) (e w) = asaedaHaagerupDual.adj v w := he
  have h1 : e 1 = 8 := by
    have := he' 0 1
    rw [hb'] at this
    generalize e 1 = x at this
    revert x; decide
  have h2 : e 2 = 7 := by
    have := he' 1 2
    have h0 := e.injective.ne (show (2 : Fin 12) ≠ 0 by decide)
    rw [h1] at this
    rw [hb'] at h0
    generalize e 2 = x at this h0
    revert x; decide
  have h3 : e 3 = 6 := by
    have := he' 2 3
    have h0 := e.injective.ne (show (3 : Fin 12) ≠ 1 by decide)
    rw [h2] at this
    rw [h1] at h0
    generalize e 3 = x at this h0
    revert x; decide
  have h4 : ∑ w, asaedaHaagerupDual.adj 6 (e w) = ∑ w, asaedaHaagerupDual.adj 3 w :=
    Finset.sum_congr rfl fun w _ => by rw [← h3]; exact he' 3 w
  rw [e.sum_comp (asaedaHaagerupDual.adj 6)] at h4
  exact absurd h4 (by decide)

/-- The two graphs of the pair are not isomorphic: they have fifteen and twelve vertices. -/
theorem not_asaedaHaagerup_isomorphic_asaedaHaagerupDual :
    ¬ asaedaHaagerup.Isomorphic asaedaHaagerupDual := by
  rintro ⟨e, -, -⟩
  exact absurd (Fintype.card_congr e) (by decide)

end PointedGraph
