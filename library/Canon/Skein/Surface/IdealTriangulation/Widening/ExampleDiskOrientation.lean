import Canon.Skein.Surface.IdealTriangulation.Widening.RecoversSource

noncomputable section
open Set Metric CombinatorialTriangulation

namespace IdealTriangulationSanity

/-- At the counter-clockwise points `1, i, -1` of the unit circle, some homeomorphism
`Φ : Δ² ≃ₜ closedBall 0 1` sends `v₀ v₁ v₂` to `1, i, -1`, and for every side `i` and every
point `x` of it the triple `Φ vᵢ, Φ x, Φ v_{i+1}` has positive signed area.
Catalogue: qt-def-ideal-triangle. -/
theorem exists_homeomorph_idealTriangle_disk_one_I_neg_one :
    ∃ Φ : stdSimplex ℝ (Fin 3) ≃ₜ closedBall (0 : ℂ) 1,
      ((Φ (vertex 0) : ℂ) = 1 ∧ (Φ (vertex 1) : ℂ) = Complex.I ∧ (Φ (vertex 2) : ℂ) = -1) ∧
      ∀ i, ∀ x ∈ idealTriangleSide i,
        0 < ((Φ x : ℂ) - Φ (vertex i)).re * ((Φ (vertex (i + 1)) : ℂ) - Φ (vertex i)).im -
          ((Φ x : ℂ) - Φ (vertex i)).im * ((Φ (vertex (i + 1)) : ℂ) - Φ (vertex i)).re := by
  obtain ⟨Φ, hv, hor, -⟩ := exists_homeomorph_idealTriangle_disk 1 Complex.I (-1)
    (by simp) (by simp) (by simp) (by simp [Complex.ext_iff]) (by simp [Complex.ext_iff])
    (by norm_num)
  exact ⟨Φ, hv, hor (by norm_num)⟩

end IdealTriangulationSanity
end
