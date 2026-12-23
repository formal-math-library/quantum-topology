/-
Positive charts of the blocks of triangles.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.ChartSigns
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.TriangleChart

/-!
# Positive charts of triangle blocks

The product chart of the block of a triangle, with the last coordinate turned over if necessary,
is a positive cube of the manifold.

## Main results

* `HandleCalculus.exists_positive_triangleChart`: the chart.
-/

noncomputable section

open Set Function Metric Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.MarkedSphere
open Canon.GluingSpines (chainSet restrict fullSet)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {W K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c}
  {X : Set E} {σ : Finset E}

/-- The chart of the block of a triangle, turned over if necessary, is positive. -/
theorem exists_positive_triangleChart (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (ω : W.Orientation 4) (hK : K.IsCombinatorialManifoldWithBoundary 4)
    (hKW : K.space = W.space) (hX : IsFlatSimpleSubpolyhedron X K.space)
    (hfull : fullSet K X = X) (hc₁ : IsCentreMap (derived K c hc) c₁)
    (hσ : σ ∈ K.faces) (hσ3 : σ.card = 3) (hσX : (σ : Set E) ⊆ X) :
    ∃ (g : (Fin 4 → ℝ) → E) (α β : (Fin 2 → ℝ) → E),
      ω.IsPositiveCube g ∧
      IsPiecewiseAffineBijOn g (Icc (-1) 1) (dualCell (derived K c hc) c₁ {c σ}) ∧
      IsPiecewiseAffineBijOn α (plBall 2) (chainSet (derived K c hc) c₁ (lowChains K c σ)) ∧
      α 0 = c σ ∧
      α '' plSphere 1 = chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}}) ∧
      IsPiecewiseAffineBijOn β (plBall 2) (chainSet (derived K c hc) c₁ (upChains K c σ)) ∧
      β 0 = c σ ∧
      β '' plSphere 1 = chainSet (derived K c hc) c₁ (upChains K c σ \ {{c σ}}) ∧
      (∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, splitMap σ hc₁ (g q) =
        (α (toComplex.symm (LineField.planeCoord q)), β (toComplex.symm (normalCoord q)))) ∧
      (∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ X ↔ normalCoord q = 0) ∧
      (∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1,
        g q ∈ ⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K c hc) c₁ {c σ, c τ} ↔
          ‖toComplex.symm (LineField.planeCoord q)‖ = 1) ∧
      X ∩ dualCell (derived K c hc) c₁ {c σ} ⊆ openFace σ := by
  obtain ⟨g, α, β, hg, hα, hα0, hαs, hβ, hβ0, hβs, hsplit, hgX, hgW, -, -, hopen⟩ :=
    exists_triangleChart hK hX hfull hc₁ hσ hσ3 hσX
  have hcube : IsPLEmbeddingOn (Icc (-1) 1) g :=
    Canon.GluingSpines.isPLEmbeddingOn_of_injOn (isCompactPolyhedron_Icc _ _)
      hg.isPiecewiseAffineOn hg.bijOn.injOn
  have hsub : g '' Icc (-1) 1 ⊆ W.space := by
    rw [hg.bijOn.image_eq, ← hKW]
    exact (dualCell_subset_space hc₁).trans (isSubdivision_derived hc).space_eq.subset
  rcases exists_positive_cube (ω := ω) hW hcube hsub with hpos | hpos
  · exact ⟨g, α, β, hpos, hg, hα, hα0, hαs, hβ, hβ0, hβs, hsplit, hgX, hgW, hopen⟩
  -- turn the last coordinate over
  let r : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ :=
    LinearMap.pi ![LinearMap.proj (R := ℝ) (0 : Fin 2), -LinearMap.proj (R := ℝ) (1 : Fin 2)]
  have hr : ∀ z : Fin 2 → ℝ, r z = ![z 0, -z 1] := fun z ↦ by
    funext i
    fin_cases i <;> simp [r]
  have hrr : ∀ z, r (r z) = z := fun z ↦ by
    funext i
    fin_cases i <;> simp [hr]
  have hrabs : ∀ z i, |r z i| = |z i| := fun z i ↦ by fin_cases i <;> simp [hr]
  have hrball : BijOn r (plBall 2) (plBall 2) :=
    ⟨fun z hz i ↦ (hrabs z i).trans_le (hz i), fun a _ b _ e ↦ by rw [← hrr a, e, hrr],
      fun z hz ↦ ⟨r z, fun i ↦ (hrabs z i).trans_le (hz i), hrr z⟩⟩
  have hrsph : r '' plSphere 1 = plSphere 1 := by
    refine Subset.antisymm ?_ fun z hz ↦ ?_
    · rintro _ ⟨z, ⟨hz, i, hi⟩, rfl⟩
      exact ⟨fun j ↦ (hrabs z j).trans_le (hz j), i, (hrabs z i).trans hi⟩
    · obtain ⟨hz', i, hi⟩ := hz
      exact ⟨r z, ⟨fun j ↦ (hrabs z j).trans_le (hz' j), i, (hrabs z i).trans hi⟩, hrr z⟩
  have hrPA : IsPiecewiseAffineBijOn r (plBall 2) (plBall 2) :=
    ⟨isPiecewiseAffineOn_continuousAffineMap
      ⟨r.toAffineMap, r.continuous_of_finiteDimensional⟩ _, hrball⟩
  have hneg : IsPiecewiseAffineBijOn negLastCoord (Icc (-1 : Fin 4 → ℝ) 1) (Icc (-1) 1) :=
    ⟨isPiecewiseAffineOn_continuousAffineMap
      ⟨negLastCoord.toAffineMap, negLastCoord.continuous_of_finiteDimensional⟩ _,
      fun q hq ↦ negLastCoord_mem hq, fun a _ b _ e ↦ by
        rw [← negLastCoord_negLastCoord a, e, negLastCoord_negLastCoord],
      fun q hq ↦ ⟨negLastCoord q, negLastCoord_mem hq, negLastCoord_negLastCoord q⟩⟩
  have hpl : ∀ q, LineField.planeCoord (negLastCoord q) = LineField.planeCoord q := fun q ↦ by
    apply Complex.ext <;> simp [LineField.planeCoord, negLastCoord_apply]
  have hnp : ∀ q, toComplex.symm (normalCoord (negLastCoord q)) =
      r (toComplex.symm (normalCoord q)) := fun q ↦ by
    funext i
    fin_cases i <;> simp [hr, normalCoord, negLastCoord_apply, toComplex]
  refine ⟨g ∘ negLastCoord, α, β ∘ r, hpos, hg.comp hneg, hα, hα0, hαs, hβ.comp hrPA,
    by simp [hβ0], by rw [image_comp, hrsph, hβs], fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_,
    hopen⟩
  · rw [comp_apply, hsplit _ (negLastCoord_mem hq), hpl, hnp]
    rfl
  · rw [comp_apply, hgX _ (negLastCoord_mem hq), normalCoord_negLastCoord]
    simp
  · rw [comp_apply, hgW _ (negLastCoord_mem hq), hpl]

end HandleCalculus

end
