import Canon.Lemmas.Geometry.SpaceForm.Metric
import Canon.Riemannian.ConstantCurvature
import Canon.Riemannian.Witnesses

/-!
# Tests for metrics of constant sectional curvature

Examples: the upper sheet of the hyperboloid in every dimension and `dr² + e^{2r} (dμ² + dλ²)` on
`ℝ³` have curvature `-1`, Euclidean space has curvature `0`. In dimension at least two the
constant is determined; in dimension one there is no condition.
-/

namespace Riemannian.ConstantCurvatureSanity

open scoped Manifold ContDiff
open Bundle
open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- A space admits a complete metric with curvatures in `{κ}` exactly when it is a Hausdorff,
second countable smooth manifold with a complete metric of constant curvature `κ`. -/
theorem admits_singleton_iff (n : ℕ) (X : Type*) [TopologicalSpace X] (κ : ℝ) :
    AdmitsCompleteMetricWithCurvatureIn n X {κ} ↔ T2Space X ∧ SecondCountableTopology X ∧
      ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) X) (_ : IsManifold (𝓡 n) ∞ X)
        (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : X => TangentSpace (𝓡 n) x)),
        IsComplete g ∧ HasConstantCurvature g κ :=
  Iff.rfl

/-- The upper sheet of the hyperboloid, with the restriction of the Lorentz form, has constant
curvature `-1` in every dimension. -/
theorem hyperboloid (n : ℕ)
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : SpaceForm.upperSheet n => TangentSpace (𝓡 n) x))
    (hg : ∀ p, g.inner p = SpaceForm.hyperbolicMetric p) : HasConstantCurvature g (-1) := by
  intro e he y hy u v huv
  rw [show g.inner = fun p => SpaceForm.hyperbolicMetric p from funext hg]
  exact SpaceForm.sectionalCurvature_hyperbolicMetric he hy huv

/-- The upper sheet of the hyperboloid carries such a metric. -/
theorem exists_hyperboloid (n : ℕ) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : SpaceForm.upperSheet n => TangentSpace (𝓡 n) x), HasConstantCurvature g (-1) :=
  ⟨LocalModels.metric (SpaceForm.isLocalMetric_hyperbolic (n := n)),
    hyperboloid n _ fun p => (SpaceForm.hyperbolicMetric_eq p).symm⟩

/-- The metric `dr² + e^{2r} (dμ² + dλ²)` of `ℝ³` is complete with constant curvature `-1`. -/
theorem horospherical :
    IsComplete hyperbolicMetric ∧ HasConstantCurvature hyperbolicMetric (-1) := by
  refine ⟨isComplete_hyperbolicMetric, fun e he y _ u v huv => ?_⟩
  rw [chartedSpaceSelf_atlas] at he
  subst he
  rw [show chartMetric hyperbolicMetric.inner (OpenPartialHomeomorph.refl _) =
      warpedMetric Real.exp Real.exp from
    funext fun z => Pinched.chartMetric_refl (warpedMetric Real.exp Real.exp) z]
  exact Warped.sectionalCurvature_exp y huv

/-- Euclidean space has constant curvature `0`. -/
theorem euclidean (n : ℕ) : HasConstantCurvature (flatMetric (EuclideanSpace ℝ (Fin n))) 0 := by
  intro e he y hy u v huv
  exact SpaceForm.sectionalCurvature_innerSL he hy huv

/-- In dimension at least two a nonempty manifold has at most one constant curvature. -/
theorem unique {n : ℕ} (hn : 2 ≤ n) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [Nonempty M]
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {κ κ' : ℝ}
    (h : HasConstantCurvature g κ) (h' : HasConstantCurvature g κ') : κ = κ' := by
  obtain ⟨x⟩ := ‹Nonempty M›
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hli : LinearIndependent ℝ
      ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have hi := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w i) hst
    have hj := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w j) hst
    simp [i, j] at hi hj
    exact ⟨hi, hj⟩
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  rw [← h _ he _ hy _ _ hli, h' _ he _ hy _ _ hli]

/-- Euclidean three-space is not hyperbolic. -/
theorem not_euclidean :
    ¬ HasConstantCurvature (flatMetric (EuclideanSpace ℝ (Fin 3))) (-1) :=
  fun h => absurd (unique (by norm_num) (euclidean 3) h) (by norm_num)

/-- In dimension one there are no planes, so every metric qualifies. -/
theorem dimension_one {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : M => TangentSpace (𝓡 1) x)) (κ : ℝ) : HasConstantCurvature g κ := by
  intro e _ y _ u v huv
  have h := huv.fintype_card_le_finrank
  simp at h

end Riemannian.ConstantCurvatureSanity
