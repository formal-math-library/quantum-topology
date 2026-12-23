import Canon.AlgebraicTopology.TQFT.Defect.Stratification

open Set Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.Defect.Stratification

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

/-- `ℝᵈ × ℝᵏ ≅ ℝᵈ⁺ᵏ`, concatenating coordinates. -/
def concatEquiv (d k : ℕ) : (𝔼 d × 𝔼 k) ≃L[ℝ] 𝔼 (d + k) :=
  (((EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv.prodCongr
      (EuclideanSpace.equiv (Fin k) ℝ).toLinearEquiv).trans
    ((LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin k) ℝ ℝ).symm.trans
      ((LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm).trans
        (EuclideanSpace.equiv (Fin (d + k)) ℝ).symm.toLinearEquiv))).toContinuousLinearEquiv

/-- The coordinate plane `ℝᵈ ⊂ ℝᵈ⁺ᵏ`, `v ↦ (v, 0)`. -/
def coordInclusion (d k : ℕ) (v : 𝔼 d) : 𝔼 (d + k) := concatEquiv d k (v, 0)

/-- The coordinate inclusion is a smooth immersion, with complement `ℝᵏ`. -/
theorem isImmersion_coordInclusion (d k : ℕ) :
    IsImmersion (𝓡 d) (𝓡 (d + k)) ∞ (coordInclusion d k) := by
  refine ⟨𝔼 k, inferInstance, inferInstance, fun x => ?_⟩
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    ((concatEquiv d k).continuous.comp (Continuous.prodMk_left 0)).continuousAt
    (concatEquiv d k) (chartAt (𝔼 d) x) (chartAt (𝔼 (d + k)) (coordInclusion d k x))
    (mem_chart_source _ x) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas _) ?_
  intro y _
  simp [coordInclusion, chartAt_self_eq]

/-- The coordinate inclusion is a topological embedding. -/
theorem isEmbedding_coordInclusion (d k : ℕ) : IsEmbedding (coordInclusion d k) :=
  (concatEquiv d k).toHomeomorph.isEmbedding.comp (isEmbedding_prodMkLeft 0)

/-- The coordinate plane `ℝᵈ × {0}` is closed in `ℝᵈ⁺ᵏ`. -/
theorem isClosed_range_coordInclusion (d k : ℕ) : IsClosed (range (coordInclusion d k)) := by
  have h : range (coordInclusion d k) = concatEquiv d k '' (univ ×ˢ {0}) := by
    ext z
    simp [coordInclusion, eq_comm]
  rw [h]
  exact (concatEquiv d k).toHomeomorph.isClosedMap _ (isClosed_univ.prod isClosed_singleton)

/-- The coordinate `d`-plane as a defect of `ℝᵈ⁺ᵏ`. -/
def coordPlaneDefect (d k : ℕ) : Manifold.Defect (d + k) d (𝔼 (d + k)) where
  W := 𝔼 d
  emb := coordInclusion d k
  isSmoothEmbedding := ⟨isImmersion_coordInclusion d k, isEmbedding_coordInclusion d k⟩
  isClosed_range := isClosed_range_coordInclusion d k

/-- The straight line `ℝ ⊂ ℝ³`, `t ↦ (t, 0, 0)`, as a `1`-dimensional defect of the
`3`-manifold `ℝ³`: a properly embedded (non-compact) unknot. -/
def lineDefect : Manifold.Defect 3 1 (𝔼 3) := coordPlaneDefect 1 2

/-- The line is a proper subset of `ℝ³`: the point `(0, 0, 1)` is off it. -/
theorem range_lineDefect_ne_univ : range lineDefect.emb ≠ univ := by
  intro h
  obtain ⟨v, hv⟩ := h.symm ▸ mem_univ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have := congrArg (fun z : 𝔼 3 => z 2) hv
  have h2 : finSumFinEquiv.symm (2 : Fin (1 + 2)) = Sum.inr 1 := rfl
  simp [h2, lineDefect, coordPlaneDefect, coordInclusion, concatEquiv] at this

end QT.Witnesses.AlgebraicTopology.TQFT.Defect.Stratification
