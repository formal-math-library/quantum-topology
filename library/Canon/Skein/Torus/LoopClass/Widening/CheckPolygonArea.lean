import Canon.Skein.Torus.LoopClass

noncomputable section

namespace LoopClass.PolygonAreaRows

/-- The fallback: for an alternating form `ω`, closing the sides
`y₀, …, y_{n-1}` by the chord `-Σ yᵢ` leaves `Area` unchanged. So off the regime `Σ yᵢ = 0`
the value is the area of the closed polygon, and on the regime the added side is `0`.
Catalogue: qt-not-area-of-a-polygon-of-homology-vectors. -/
theorem polygonArea_snoc_neg_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : LinearMap.BilinForm ℝ E) (hω : ω.IsAlt) {n : ℕ} (y : Fin n → E) :
    ω.polygonArea (Fin.snoc y (-∑ i, y i) : Fin (n + 1) → E) = ω.polygonArea y := by
  have hS : ∑ i, ω (y i) (-∑ k, y k) = 0 := by
    rw [← LinearMap.sum_apply, ← map_sum, map_neg, hω.self_eq_zero, neg_zero]
  have hlast : ∀ j : Fin n, ¬ Fin.last n < Fin.castSucc j := fun j ↦ not_lt.mpr (Fin.le_last _)
  unfold LinearMap.BilinForm.polygonArea
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, if_true, hlast, if_false, lt_irrefl,
    Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, hS]

/-- Test off the regime: the sides `α, β` do not close up (`α + β ≠ 0`), and their area is `½`.
Catalogue: qt-not-area-of-a-polygon-of-homology-vectors. -/
theorem polygonArea_open_alpha_beta :
    (∑ i, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) i ≠ 0) ∧
      torusIntersectionForm.polygonArea (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) = 1 / 2 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 := congrFun h 0
    simp [Fin.sum_univ_two] at h0
  · simp (config := { decide := true }) only [LinearMap.BilinForm.polygonArea,
      torusIntersectionForm, LinearMap.mk₂_apply, Fin.sum_univ_two, Matrix.cons_val]
    all_goals norm_num [Fin.lt_def]

end LoopClass.PolygonAreaRows
