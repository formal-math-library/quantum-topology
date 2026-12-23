/-
Tests for the principal graphs of the 2D2 subfactor.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwo.Pointed
import Canon.Published3.Subfactor.TwoDTwoGraph

/-!
# Tests for the principal graphs of the 2D2 subfactor

* the numbers of edges at each vertex;
* both graphs have a positive eigenvector for the eigenvalue `√(3 + √5)`, the square root of the
  index, with the entry `1` at the base: the dimensions of the bimodules;
* the squares of the dimensions at the vertices of even distance have the same sum for both graphs;
* they are the graphs `FarTopology.Subfactor.TwoDTwo.bigPointed` and `smallPointed`.
-/

namespace Published3.TwoDTwoGraphSanity

open Published3.Subfactor Real

/-- The numbers of edges at the vertices. -/
theorem valence :
    (∀ v, ∑ w, twoDTwoGraph.adj v w = ![1, 2, 3, 3, 3, 1, 2, 2, 1, 2] v) ∧
      ∀ v, ∑ w, twoDTwoDualGraph.adj v w = ![1, 2, 3, 2, 2, 3, 2, 1] v := by
  decide

/-- The dimensions of the bimodules at the vertices of the first graph, where `δ` is the square root
of the index and `φ` the golden ratio. -/
noncomputable def dim (δ φ : ℝ) : Fin 10 → ℝ :=
  ![1, δ, φ ^ 3, δ * φ, δ * φ, φ, φ ^ 2, φ ^ 2, φ, δ]

/-- The dimensions of the bimodules at the vertices of the second graph. -/
noncomputable def dualDim (δ φ : ℝ) : Fin 8 → ℝ :=
  ![1, δ, φ ^ 3, δ * φ, δ * φ, φ ^ 3, δ, 1]

/-- The equation of an eigenvector, from those of `δ` and `φ`. -/
theorem perron_aux {δ φ : ℝ} (hδ : δ * δ = 2 * φ + 2) (hφ : φ ^ 2 = φ + 1) :
    (∀ v, ∑ w, (twoDTwoGraph.adj v w : ℝ) * dim δ φ w = δ * dim δ φ v) ∧
      ∀ v, ∑ w, (twoDTwoDualGraph.adj v w : ℝ) * dualDim δ φ w = δ * dualDim δ φ v := by
  have h : twoDTwoGraph.adj = ![![0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 1, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0]] := by decide
  have h' : twoDTwoDualGraph.adj = ![![0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 1, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0]] := by decide
  rw [h, h']
  constructor <;> intro v <;> fin_cases v <;> simp [Fin.sum_univ_succ, dim, dualDim] <;>
    first
    | linear_combination (φ + 1) * hφ - hδ
    | linear_combination -δ * (φ + 1) * hφ
    | linear_combination φ * hφ - φ * hδ
    | linear_combination -δ * hφ
    | linear_combination 2 * hφ - hδ
    | linear_combination 2 * φ * hφ - φ * hδ

/-- The index is twice the square of the golden ratio. -/
theorem index_eq : √(3 + √5) * √(3 + √5) = 2 * goldenRatio + 2 := by
  rw [mul_self_sqrt (by positivity), goldenRatio]
  ring

/-- The square root of the index is an eigenvalue of both graphs, and the dimensions are a positive
eigenvector. -/
theorem perron : (∀ v, 0 < dim √(3 + √5) goldenRatio v) ∧ (∀ v, 0 < dualDim √(3 + √5) goldenRatio v) ∧
    (∀ v, ∑ w, (twoDTwoGraph.adj v w : ℝ) * dim √(3 + √5) goldenRatio w =
      √(3 + √5) * dim √(3 + √5) goldenRatio v) ∧
    ∀ v, ∑ w, (twoDTwoDualGraph.adj v w : ℝ) * dualDim √(3 + √5) goldenRatio w =
      √(3 + √5) * dualDim √(3 + √5) goldenRatio v := by
  have hδ : 0 < √(3 + √5) := sqrt_pos.2 (by positivity)
  have hφ := goldenRatio_pos
  refine ⟨fun v => ?_, fun v => ?_, perron_aux index_eq goldenRatio_sq⟩
  · fin_cases v <;> simp only [dim] <;> simp <;> positivity
  · fin_cases v <;> simp only [dualDim] <;> simp <;> positivity

/-- Both graphs are those of one subfactor: the dimensions at even distance have the same sum of
squares. -/
theorem sum_sq : ∑ v ∈ {0, 2, 5, 6, 7, 8}, dim √(3 + √5) goldenRatio v ^ 2 =
    ∑ v ∈ {0, 2, 5, 7}, dualDim √(3 + √5) goldenRatio v ^ 2 := by
  have hφ := goldenRatio_sq
  generalize √(3 + √5) = δ
  generalize goldenRatio = φ at *
  simp [dim, dualDim]
  linear_combination (-φ ^ 4 - φ ^ 3 - φ + 1) * hφ

/-- The first graph, with another numbering. -/
theorem isomorphic_bigPointed :
    twoDTwoGraph.Isomorphic FarTopology.Subfactor.TwoDTwo.bigPointed :=
  ⟨⟨![0, 6, 1, 7, 8, 2, 3, 4, 5, 9], ![0, 2, 5, 6, 7, 8, 1, 3, 4, 9], by decide, by decide⟩, rfl,
    by decide⟩

/-- The second graph, with another numbering. -/
theorem isomorphic_smallPointed :
    twoDTwoDualGraph.Isomorphic FarTopology.Subfactor.TwoDTwo.smallPointed :=
  ⟨⟨![0, 4, 1, 5, 6, 2, 7, 3], ![0, 2, 5, 7, 1, 3, 4, 6], by decide, by decide⟩, rfl, by decide⟩

end Published3.TwoDTwoGraphSanity
