import Canon.Published3.PrincipalGraph.PerronFrobeniusWeight
import Canon.Lemmas.Matrix.FinsuppOpNorm
import Canon.Lemmas.PerronFrobenius.SubInvariant
import Canon.PlanarAlgebra.GraphPlanarAlgebra
import Canon.PrincipalGraph.AsaedaHaagerup
import Canon.PrincipalGraph.Dynkin
import Canon.PrincipalGraph.Haagerup
import Canon.PrincipalGraph.Norm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the Perron–Frobenius weights

* a connected finite graph has exactly one system of weights, and the eigenvalue is the norm of the
  graph;
* the weights of the Asaeda–Haagerup pair and of the Haagerup pair of graphs, as polynomials in the
  square roots of the indices `(5 + √17) / 2` and `(5 + √13) / 2`;
* on a path of three vertices, constant weights and an eigenvector that vanishes somewhere are not
  allowed;
* comparison with the Perron–Frobenius pairs of a bipartite graph.
-/

namespace Published3

open PointedGraph

variable {V : Type*} [Fintype V] {G : PointedGraph V}

/-- The square root of `(5 + √17) / 2` is a root of `x ^ 4 - 5 * x ^ 2 + 2`. -/
private theorem asaedaHaagerup_root {β : ℝ} (hβ : β = √((5 + √17) / 2)) :
    0 < β ∧ 1 < |β| ∧ 2 < β ^ 2 ∧ β ^ 4 = 5 * β ^ 2 - 2 := by
  have h17 : √17 ^ 2 = (17 : ℝ) := Real.sq_sqrt (by norm_num)
  have h2 : β ^ 2 = (5 + √17) / 2 := hβ ▸ Real.sq_sqrt (by positivity)
  have hpos : 0 < β := hβ ▸ Real.sqrt_pos.2 (by positivity)
  have h3 : 2 < β ^ 2 := by linarith [Real.sqrt_nonneg 17]
  refine ⟨hpos, by rw [abs_of_pos hpos]; nlinarith, h3, ?_⟩
  linear_combination (β ^ 2 + (5 + √17) / 2 - 5) * h2 + (1 / 4 : ℝ) * h17

/-- The square root of `(5 + √13) / 2` is a root of `x ^ 4 - 5 * x ^ 2 + 3`. -/
private theorem haagerup_root {β : ℝ} (hβ : β = √((5 + √13) / 2)) :
    0 < β ∧ 1 < |β| ∧ 2 < β ^ 2 ∧ β ^ 4 = 5 * β ^ 2 - 3 := by
  have h13 : √13 ^ 2 = (13 : ℝ) := Real.sq_sqrt (by norm_num)
  have h2 : β ^ 2 = (5 + √13) / 2 := hβ ▸ Real.sq_sqrt (by positivity)
  have hpos : 0 < β := hβ ▸ Real.sqrt_pos.2 (by positivity)
  have h3 : 2 < β ^ 2 := by linarith [Real.sqrt_nonneg 13]
  refine ⟨hpos, by rw [abs_of_pos hpos]; nlinarith, h3, ?_⟩
  linear_combination (β ^ 2 + (5 + √13) / 2 - 5) * h2 + (1 / 4 : ℝ) * h13

/-- Property. The eigenvalue is the norm of the graph. -/
theorem IsPerronFrobeniusWeight.graphNorm_eq {β : ℝ} {μ : V → ℝ}
    (h : IsPerronFrobeniusWeight G β μ) : G.graphNorm = ENNReal.ofReal β :=
  have : Nonempty V := ⟨G.base⟩
  FinsuppOpNorm.eq_ofReal_of_pos_eigenvector (fun v w => (G.adj v w : ℝ)) _ rfl
    (fun _ _ => Nat.cast_nonneg _) (fun v w => by rw [G.adj_comm]) μ h.2.1 h.2.2

/-- Property. The eigenvalue is not negative. -/
theorem IsPerronFrobeniusWeight.eigenvalue_nonneg {β : ℝ} {μ : V → ℝ}
    (h : IsPerronFrobeniusWeight G β μ) : 0 ≤ β :=
  nonneg_of_mul_nonneg_left (h.2.2 G.base ▸ Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (h.2.1 w).le) (h.2.1 G.base)

/-- Property. A connected finite graph has a system of Perron–Frobenius weights. -/
theorem exists_isPerronFrobeniusWeight (hG : G.IsConnected) :
    ∃ β μ, IsPerronFrobeniusWeight G β μ := by
  let M : Matrix V V ℝ := Matrix.of fun v w => (G.adj v w : ℝ)
  have hM : M.IsIrreducibleUnder id := by
    intro A ⟨a, ha⟩ _ hA
    refine Set.eq_univ_of_forall fun b => ?_
    obtain ⟨p⟩ := hG.preconnected a b
    induction p with
    | nil => exact ha
    | @cons u v w huv q ih =>
      refine ih (hA u ha v (Nat.cast_ne_zero.2 ?_))
      rcases ((SimpleGraph.fromRel_adj _ _ _).1 huv).2 with h | h
      · exact h
      · rwa [G.adj_comm]
  obtain ⟨x, hx, -, h⟩ := hM.exists_eigenvector (fun _ _ => Nat.cast_nonneg _)
    (fun _ => rfl) fun _ _ => rfl
  refine ⟨M.subInvariantRadius, fun v => (x G.base)⁻¹ * x v, inv_mul_cancel₀ (hx G.base).ne',
    fun v => mul_pos (inv_pos.2 (hx G.base)) (hx v), fun v => ?_⟩
  have hv : ∑ w, (G.adj v w : ℝ) * x w = M.subInvariantRadius * x v := congrFun h v
  simp_rw [mul_left_comm _ (x G.base)⁻¹, ← Finset.mul_sum, hv]

/-- Property. A connected finite graph has only one system of Perron–Frobenius weights. -/
theorem IsPerronFrobeniusWeight.unique (hG : G.IsConnected) {β β' : ℝ} {μ μ' : V → ℝ}
    (h : IsPerronFrobeniusWeight G β μ) (h' : IsPerronFrobeniusWeight G β' μ') :
    β' = β ∧ μ' = μ := by
  have hβ : β' = β := by
    have := h.graphNorm_eq.symm.trans h'.graphNorm_eq
    exact ((ENNReal.ofReal_eq_ofReal_iff h.eigenvalue_nonneg h'.eigenvalue_nonneg).1 this).symm
  subst hβ
  refine ⟨rfl, ?_⟩
  have : Nonempty V := ⟨G.base⟩
  obtain ⟨a, ha⟩ := Finite.exists_min fun v => μ' v / μ v
  set t := μ' a / μ a
  have hx : ∀ v, 0 ≤ μ' v - t * μ v := fun v =>
    sub_nonneg.2 ((le_div_iff₀ (h.2.1 v)).1 (ha v))
  have hxa : μ' a - t * μ a = 0 := by
    rw [div_mul_cancel₀ _ (h.2.1 a).ne', sub_self]
  have hsum : ∀ v, ∑ w, (G.adj v w : ℝ) * (μ' w - t * μ w) = β' * (μ' v - t * μ v) := fun v => by
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ t, ← Finset.mul_sum]
    rw [h.2.2 v, h'.2.2 v]
  have hall : ∀ b, μ' b - t * μ b = 0 := fun b => by
    obtain ⟨p⟩ := hG.preconnected a b
    clear ha
    generalize t = t at *
    induction p with
    | nil => exact hxa
    | @cons u v w huv q ih =>
      refine ih ?_
      have h0 := hsum u
      rw [hxa, mul_zero] at h0
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
        mul_nonneg (Nat.cast_nonneg _) (hx w)).1 h0 v (Finset.mem_univ v)
      refine (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 ?_)
      rcases ((SimpleGraph.fromRel_adj _ _ _).1 huv).2 with h | h
      · exact h
      · rwa [G.adj_comm]
  have ht : t = 1 := by
    have := hall G.base
    rw [h.1, h'.1, mul_one, sub_eq_zero] at this
    exact this.symm
  exact funext fun v => by simpa [ht, sub_eq_zero] using hall v

/-- Value. The weights of the first graph of the Asaeda–Haagerup pair, in terms of the square root
`β` of the index `(5 + √17) / 2`. -/
theorem isPerronFrobeniusWeight_asaedaHaagerup {β : ℝ} (hβ : β = √((5 + √17) / 2)) :
    IsPerronFrobeniusWeight asaedaHaagerup β
      ![1, β, β ^ 2 - 1, β ^ 3 - 2 * β, 2 * β ^ 2 - 1, β ^ 3 + β, 2 * β ^ 2 - 1, β ^ 3 - 2 * β,
        β ^ 2 - 1, β, 1, 2 * β ^ 2, β ^ 3 - β, β ^ 2 - 1, β ^ 2 - 1] := by
  obtain ⟨hpos, h1, h2, hroot⟩ := asaedaHaagerup_root hβ
  refine ⟨rfl, fun v => ?_, fun v => ?_⟩
  · have h3 : 0 < β ^ 3 - 2 * β := by nlinarith
    fin_cases v <;> simp <;> first | positivity | nlinarith
  · fin_cases v <;>
      simp [Fin.sum_univ_succ, asaedaHaagerup, ofSimpleGraph, SimpleGraph.adjMatrix_apply] <;>
      first | ring1 | linear_combination -hroot

/-- Value. The weights of the second graph of the Asaeda–Haagerup pair. -/
theorem isPerronFrobeniusWeight_asaedaHaagerupDual {β : ℝ} (hβ : β = √((5 + √17) / 2)) :
    IsPerronFrobeniusWeight asaedaHaagerupDual β
      ![1, β, β ^ 2 - 1, β ^ 3 - 2 * β, 2 * β ^ 2 - 1, β ^ 3 + β, 3 * β ^ 2 - 2, β ^ 3 - β,
        β ^ 2, β, β ^ 2 + 1, β ^ 3 - 2 * β] := by
  obtain ⟨hpos, h1, h2, hroot⟩ := asaedaHaagerup_root hβ
  refine ⟨rfl, fun v => ?_, fun v => ?_⟩
  · have h3 : 0 < β ^ 3 - 2 * β := by nlinarith
    fin_cases v <;> simp <;> first | positivity | nlinarith
  · fin_cases v <;>
      simp [Fin.sum_univ_succ, asaedaHaagerupDual, ofSimpleGraph, SimpleGraph.adjMatrix_apply] <;>
      first | ring1 | linear_combination -hroot

/-- Value. The weights of the first graph of the Haagerup pair, in terms of the square root `β` of
the index `(5 + √13) / 2`. -/
theorem isPerronFrobeniusWeight_haagerup {β : ℝ} (hβ : β = √((5 + √13) / 2)) :
    IsPerronFrobeniusWeight haagerup β
      ![1, β, β ^ 2 - 1, β ^ 3 - 2 * β, β ^ 2 - 1, β, 1, β ^ 2 - 1, β, 1] := by
  obtain ⟨hpos, h1, h2, hroot⟩ := haagerup_root hβ
  refine ⟨rfl, fun v => ?_, fun v => ?_⟩
  · have h3 : 0 < β ^ 3 - 2 * β := by nlinarith
    fin_cases v <;> simp <;> first | positivity | nlinarith
  · fin_cases v <;>
      simp [-Finset.sum_boole, Fin.sum_univ_succ, haagerup, ofSimpleGraph,
        SimpleGraph.adjMatrix_apply] <;>
      first | ring1 | linear_combination -hroot

/-- Value. The weights of the second graph of the Haagerup pair. -/
theorem isPerronFrobeniusWeight_haagerupDual {β : ℝ} (hβ : β = √((5 + √13) / 2)) :
    IsPerronFrobeniusWeight haagerupDual β
      ![1, β, β ^ 2 - 1, β ^ 3 - 2 * β, β ^ 2, β ^ 2 - 2, β, β] := by
  obtain ⟨hpos, h1, h2, hroot⟩ := haagerup_root hβ
  refine ⟨rfl, fun v => ?_, fun v => ?_⟩
  · have h3 : 0 < β ^ 3 - 2 * β := by nlinarith
    fin_cases v <;> simp <;> first | positivity | nlinarith
  · fin_cases v <;>
      simp [Fin.sum_univ_succ, haagerupDual, ofSimpleGraph, SimpleGraph.adjMatrix_apply] <;>
      first | ring1 | linear_combination -hroot

/-- Non-example. On the path with three vertices, pointed at an end, the weights are `1, √2, 1`.
Equal weights are no Perron–Frobenius weights, and neither is the eigenvector `1, 0, -1`. -/
theorem isPerronFrobeniusWeight_dynkinTypeA_three :
    IsPerronFrobeniusWeight (dynkinTypeA 3) √2 ![1, √2, 1] ∧
      (∀ β, ¬ IsPerronFrobeniusWeight (dynkinTypeA 3) β ![1, 1, 1]) ∧
      ∀ β, ¬ IsPerronFrobeniusWeight (dynkinTypeA 3) β ![1, 0, -1] := by
  refine ⟨⟨rfl, fun v => ?_, fun v => ?_⟩, fun β h => ?_, fun β h => ?_⟩
  · fin_cases v <;> simp
  · fin_cases v <;>
      simp [Fin.sum_univ_succ, dynkinTypeA, ofSimpleGraph, SimpleGraph.adjMatrix_apply]
    norm_num
  · have h0 := h.2.2 0
    have h1 := h.2.2 1
    simp [Fin.sum_univ_succ, dynkinTypeA, ofSimpleGraph, SimpleGraph.adjMatrix_apply] at h0 h1
    linarith
  · exact lt_irrefl _ (h.2.1 1)

/-- Comparison. For a bipartite graph with at least one edge at the base vertex, the weights are
the Perron–Frobenius pair whose vector is `1` at the base vertex. -/
theorem isPerronFrobeniusWeight_iff_isPerronFrobenius (H : BipartiteMultigraph V)
    (hH : H.adj = G.adj) {v : V} (hv : G.adj G.base v ≠ 0) (β : ℝ) (μ : V → ℝ) :
    IsPerronFrobeniusWeight G β μ ↔ μ G.base = 1 ∧ H.IsPerronFrobenius β μ := by
  rw [IsPerronFrobeniusWeight, BipartiteMultigraph.IsPerronFrobenius, hH]
  refine and_congr_right fun h1 => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  have h2 := h.2 G.base
  rw [h1, mul_one] at h2
  exact h2 ▸ Finset.sum_pos' (fun w _ => mul_nonneg (Nat.cast_nonneg _) (h.1 w).le)
    ⟨v, Finset.mem_univ v, mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hv)) (h.1 v)⟩

end Published3
