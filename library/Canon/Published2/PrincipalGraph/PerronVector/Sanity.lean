/-
Tests of the Perron–Frobenius vector of a pointed graph.
-/
import Canon.Lemmas.Links2.PrincipalGraph.PerronVectorValues
import Canon.PlanarAlgebra.GraphPlanarAlgebra
import Canon.PrincipalGraph.Norm
import Canon.PrincipalGraph.Norm.Sanity
import Canon.Published2.PrincipalGraph.DimensionFunction
import Canon.Published2.PrincipalGraph.PerronVector

namespace Published2.PerronVectorTest

open Published2.PointedGraph Real

variable {V W : Type*} [Fintype V] [Fintype W] {G : PointedGraph V}

/-- The eigenvalue of the vector is the norm of the graph. -/
theorem sum_adj_mul_perronVector (hG : G.IsConnected) (v : V) :
    ∑ w, (G.adj v w : ℝ) * perronVector G hG w = G.graphNorm.toReal * perronVector G hG v := by
  have : Nonempty V := ⟨G.base⟩
  obtain ⟨δ, h⟩ := exists_sum_adj_mul_perronVector hG
  have h0 : 0 ≤ δ := by
    have h1 : 0 ≤ δ * perronVector G hG G.base := h G.base ▸
      Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (perronVector_pos hG w).le
    rwa [perronVector_base, mul_one] at h1
  rw [PointedGraph.graphNorm_eq_of_pos_eigenvector G _ (perronVector_pos hG) h,
    ENNReal.toReal_ofReal h0, h v]

/-- On a finite connected graph the vector is the only dimension function. -/
theorem isDimensionFunction_iff (hG : G.IsConnected) {δ : ℝ} {d : V → ℝ} :
    PrincipalGraph.IsDimensionFunction G δ d ↔ δ = G.graphNorm.toReal ∧ d = perronVector G hG := by
  constructor
  · intro h
    have h1 : ∀ v, ∑ w, (G.adj v w : ℝ) * d w = δ * d v := fun v =>
      (hasSum_fintype _).unique (h.eigen v)
    have h2 : d = perronVector G hG := (perronVector_eq hG h.pos h.base h1).symm
    have h3 := sum_adj_mul_perronVector hG G.base
    rw [← h2, h1, h.base, mul_one, mul_one] at h3
    exact ⟨h3, h2⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨perronVector_base hG, perronVector_pos hG, fun v =>
      sum_adj_mul_perronVector hG v ▸ hasSum_fintype _⟩

/-- An isomorphism of pointed graphs keeps the vector. -/
theorem perronVector_equiv {H : PointedGraph W} (hG : G.IsConnected) (hH : H.IsConnected)
    (e : V ≃ W) (he : e G.base = H.base) (h : ∀ v w, H.adj (e v) (e w) = G.adj v w) (v : V) :
    perronVector H hH (e v) = perronVector G hG v := by
  obtain ⟨δ, hδ⟩ := exists_sum_adj_mul_perronVector hH
  refine (congrFun (perronVector_eq (δ := δ) hG (d := fun v => perronVector H hH (e v))
    (fun v => perronVector_pos hH _) ?_ fun v => ?_) v).symm
  · rw [he, perronVector_base]
  · rw [← hδ (e v), ← e.sum_comp]
    simp only [h]

/-- For a connected bipartite graph with a Perron–Frobenius pair and a chosen vertex, the vector is
the weight of the pair divided by the weight of the chosen vertex. -/
theorem perronVector_of_isPerronFrobenius {Γ : BipartiteMultigraph V} {δ : ℝ} {lam : V → ℝ}
    (h : Γ.IsPerronFrobenius δ lam) (b : V)
    (hG : (⟨Γ.adj, Γ.adj_comm, b⟩ : PointedGraph V).IsConnected) (v : V) :
    perronVector ⟨Γ.adj, Γ.adj_comm, b⟩ hG v = lam v / lam b := by
  refine congrFun (perronVector_eq (δ := δ) hG (d := fun v => lam v / lam b)
    (fun v => div_pos (h.2.1 v) (h.2.1 b)) (div_self (h.2.1 b).ne') fun v => ?_) v
  simp only [← mul_div_assoc, ← Finset.sum_div]
  rw [h.2.2 v]

/-- The path with two vertices has the vector `(1, 1)`. -/
theorem perronVector_dynkinTypeA_two (h : (PointedGraph.dynkinTypeA 2).IsConnected) :
    perronVector (PointedGraph.dynkinTypeA 2) h = ![1, 1] := by
  refine perronVector_eq (δ := 1) h (fun v => ?_) rfl fun v => ?_
  · fin_cases v <;> simp
  · fin_cases v <;> simp [Fin.sum_univ_succ, dynkinTypeA_adj]

/-- The path with three vertices has the vector `(1, √2, 1)`. -/
theorem perronVector_dynkinTypeA_three (h : (PointedGraph.dynkinTypeA 3).IsConnected) :
    perronVector (PointedGraph.dynkinTypeA 3) h = ![1, √2, 1] := by
  refine perronVector_eq (δ := √2) h (fun v => ?_) rfl fun v => ?_
  · fin_cases v <;> simp
  · fin_cases v <;> simp [Fin.sum_univ_succ, dynkinTypeA_adj, one_add_one_eq_two]

/-- The other end of a path with at least one vertex has the entry `1` again. -/
theorem perronVector_dynkinTypeA_last {n : ℕ} (hn : 1 ≤ n) :
    perronVector (PointedGraph.dynkinTypeA n) (isConnected_dynkinTypeA n) (Fin.last (n - 1)) =
      1 := by
  have h0 : (0 : ℝ) < n + 1 := by positivity
  have h1 : (((n - 1 : ℕ) : ℝ) + 1) * (π / (n + 1)) = π - π / (n + 1) := by
    rw [Nat.cast_sub hn]
    field_simp
    push_cast
    ring
  rw [perronVector_dynkinTypeA hn, Fin.val_last, h1, sin_pi_sub]
  refine div_self (sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
  rw [div_lt_iff₀ h0]
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [pi_pos]

end Published2.PerronVectorTest
