import Canon.Skein.Teichmuller.Higher.Coordinates.Sanity

noncomputable section
namespace CoordinatesFallbackRows
open HigherTeichmuller TrivalentRibbonGraph Matrix HigherTeichmuller.Sanity

/-- Off the simplex `∑ a = m` the wedge minor is `0`, for every family of frames. -/
theorem wedgeMinor_eq_zero_of_sum_ne {m k : ℕ} (x : Fin k → Fin m → Fin m → ℚ) (a : Fin k → ℕ)
    (ha : ∑ i, a i ≠ m) : wedgeMinor x a = 0 := by
  rw [wedgeMinor, dif_neg ha]

/-- A closed value on the simplex (`m = 3`, `a = (2, 1)`): for the frames `(e₁, e₂, e₃)` and
`(2e₃, e₁, e₂)`, `Δ_{2,1} = Δ_ω(e₁, e₂, 2e₃) = 2`, not the fallback `0`. -/
theorem wedgeMinor_closed_value :
    wedgeMinor (![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![0, 0, 2], ![1, 0, 0], ![0, 1, 0]]] :
      Fin 2 → Fin 3 → Fin 3 → ℚ) ![2, 1] = 2 := by
  have hs : ∑ i, (![2, 1] : Fin 2 → ℕ) i = 3 := by simp [Fin.sum_univ_succ]
  calc _ = (Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 2]] : Matrix (Fin 3) (Fin 3) ℚ).det := by
        rw [wedgeMinor, dif_pos hs]; congr 1; ext j c; fin_cases j <;> fin_cases c <;> rfl
    _ = 2 := by simp [det_fin_three]

/-- A closed value on the domain (`m = 2`, `a = 0`): for the lines `x₁ = e₁`, `y₁ = e₂`,
`z₁ = e₁ + e₂`, `t₁ = e₁ + 2e₂`, `R_{0,0,0,0} = r⁺(x₁, y₁, z₁, t₁) = (1 · 1) / (2 · (-1)) = -1/2`.
Catalogue: qt-def-the-octahedron-cross-ratio-functions-r-a1-a2-a3-a4. -/
theorem octahedronCrossRatio_closed_value :
    octahedronCrossRatio (![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]], ![![1, 1], ![0, 1]],
      ![![1, 2], ![0, 1]]] : Fin 4 → Fin 2 → Fin 2 → ℚ) 0 = -1 / 2 := by
  rw [octahedronCrossRatio_zero]
  simp [det_fin_two]
  norm_num

/-- Off the domain (`m = 2`, `a = (1, 0, 0, 0)`, `∑ a ≠ m - 2`) the octahedron cross-ratio of the
same four lines is `0`: the fallback is met here, off the domain; on it (`a = 0`) the same lines
give `-1/2`.
Catalogue: qt-def-the-octahedron-cross-ratio-functions-r-a1-a2-a3-a4. -/
theorem octahedronCrossRatio_off_domain :
    octahedronCrossRatio (![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]], ![![1, 1], ![0, 1]],
      ![![1, 2], ![0, 1]]] : Fin 4 → Fin 2 → Fin 2 → ℚ) ![1, 0, 0, 0] = 0 := by
  have h : ∀ y : Fin 6 → Fin 2 → Fin 2 → ℚ, wedgeMinor y ![1, 0, 0, 0, 1, 1] = 0 := fun y =>
    wedgeMinor_eq_zero_of_sum_ne y _ (by simp [Fin.sum_univ_succ])
  simp only [octahedronCrossRatio]
  simp [h]

/-- Off the simplex (`m = 3`, `a = (1, 1, 0)`) the vertex function is `0` on every point of
`A_{SL₃,Γ}`, for every two-gon monodromy `s`.
Catalogue: qt-def-vertex-function-v-a-b-c. -/
theorem vertexFunction_off_simplex {Γ : TrivalentRibbonGraph}
    {s : Subgroup.center (SpecialLinearGroup (Fin 3) ℚ)}
    (L : Γ.DecoratedModuli (SpecialLinearGroup (Fin 3) ℚ) (unipotentUpper 3 ℚ) s)
    (v : Γ.Vertex) : vertexFunction L v ![1, 1, 0] = 0 := by
  have hs : ¬∑ i, (![1, 1, 0] : Fin 3 → ℕ) i = 3 := by simp [Fin.sum_univ_succ]
  unfold vertexFunction affineFlagMinor wedgeMinor; rw [dif_neg hs, mul_zero]

/-- A closed value on the simplex (`m = 2`, `a = (1, 1, 0)`), for every two-gon monodromy `s`
(`s = -1` among them): on the graph with one vertex and three legs, trivial transport, the
affine flag `U⁺` at the corners `1, 2` and `(1 + E₂₁) U⁺` at the corner `0`, the vertex function is
`Δ_ω(e₁, e₁ + e₂) = 1`, not the fallback `0`.
Catalogue: qt-def-vertex-function-v-a-b-c. -/
theorem vertexFunction_leg_closed_value (s : Subgroup.center (SpecialLinearGroup (Fin 2) ℚ)) :
    vertexFunction (Quotient.mk _
      (⟨⟨fun _ => 1, fun _ hh => (hh rfl).elim, fun _ _ => rfl⟩,
        fun c => QuotientGroup.mk (![⟨transvection (1 : Fin 2) 0 (1 : ℚ),
          det_transvection_of_ne 1 0 one_ne_zero 1⟩, 1, 1] c.2),
        fun _ hc => (hc rfl).elim⟩ :
        FlaggedLocalSystem (SpecialLinearGroup (Fin 2) ℚ)
          ({ Vertex := Unit, pair := id, pair_involutive := fun _ => rfl } :
            TrivalentRibbonGraph)
          (unipotentUpper 2 ℚ) s) :
      TrivalentRibbonGraph.DecoratedModuli (SpecialLinearGroup (Fin 2) ℚ)
        ({ Vertex := Unit, pair := id, pair_involutive := fun _ => rfl } :
          TrivalentRibbonGraph)
        (unipotentUpper 2 ℚ) s) () ![1, 1, 0] = 1 := by
  have key : ∀ L : FlaggedLocalSystem (SpecialLinearGroup (Fin 2) ℚ) legGraph
      (unipotentUpper 2 ℚ) s, L.flag ((), 2) = QuotientGroup.mk 1 →
      L.flag ((), 0) = QuotientGroup.mk ⟨transvection (1 : Fin 2) 0 (1 : ℚ),
        det_transvection_of_ne 1 0 one_ne_zero 1⟩ →
      vertexFunction (Quotient.mk _ L :
        legGraph.DecoratedModuli (SpecialLinearGroup (Fin 2) ℚ) (unipotentUpper 2 ℚ) s)
        () ![1, 1, 0] = 1 := by
    intro L h2 h0
    rw [vertexFunction_side_zero, edgeFunction_one_one_of_rep L ((), 0)
      ![1, ⟨transvection (1 : Fin 2) 0 (1 : ℚ), det_transvection_of_ne 1 0 one_ne_zero 1⟩]
      (fun i => by fin_cases i; exacts [h2, h0])]
    simp [det_fin_two, transvection, Matrix.single]
  exact key _ rfl rfl

end CoordinatesFallbackRows
