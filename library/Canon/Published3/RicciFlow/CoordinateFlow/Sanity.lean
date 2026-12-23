/-
Tests for Ricci flows in coordinates.
-/
import Canon.Lemmas.Links3.Riemannian.FlatMetric
import Canon.Lemmas.Links3.Riemannian.RoundSphere
import Canon.Lemmas.RicciFlow.Derivative
import Canon.Published3.RicciFlow.CoordinateFlow
import Canon.Riemannian.Ricci.Sanity
import Canon.Riemannian.RicciFlow

/-!
# Tests for Ricci flows in coordinates

A family of metrics on a manifold is a Ricci flow exactly if it is one in the coordinates of every
chart. The round sphere shrinks, and at rest it is no Ricci flow. A metric at rest is a smooth
family of metrics; families that jump, degenerate or are not symmetric are none.
-/

namespace Published3.RicciFlow.CoordinateFlowSanity

open Bundle Set
open scoped Manifold ContDiff
open _root_.Riemannian (centralMetric)
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

variable {n : ℕ}

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ}

/-- A family of metrics on a manifold is a Ricci flow on an interval exactly if it is one in the
coordinates of every chart of the atlas. -/
theorem isRicciFlowOn_iff :
    Riemannian.IsRicciFlowOn g I ↔ I.OrdConnected ∧ I.Nontrivial ∧
      ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
        IsCoordinateFlowOn (fun t => chartMetric (g t).inner e) I e.target := by
  refine ⟨fun h => ⟨h.ordConnected, h.nontrivial, fun e he => ?_⟩, fun h => ?_⟩
  · refine ⟨⟨h.ordConnected, h.nontrivial, e.open_target, h.contDiffOn_chartMetric e he,
      fun t _ y _ => (Riemannian.isMetricOn_chartMetric (g t) he).symm y,
      fun t _ => (Riemannian.isMetricOn_chartMetric (g t) he).pos⟩, fun t ht y hy v w => ?_⟩
    let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡 n) (𝓡 n) e.symm y
    let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡 n) (𝓡 n) e (e.symm y)
    have hBA : B.comp A = ContinuousLinearMap.id ℝ _ :=
      (mdifferentiable_of_mem_atlas (I := 𝓡 n) he).comp_symm_deriv hy
    have hB : ∀ u, B (A u) = u := fun u => congrArg (fun L => L u) hBA
    have h1 := _root_.Riemannian.ricciTensor_eq_ricci (g t) he (e.map_target hy) (A v) (A w)
    have h2 := h.derivWithin_inner t ht (e.symm y) (A v) (A w)
    rw [h1, e.right_inv hy] at h2
    refine h2.trans ?_
    change -2 * Riemannian.ricci _ y (B (A v)) (B (A w)) = _
    rw [hB, hB]
  · obtain ⟨hI, hn, h⟩ := h
    refine ⟨hI, hn, fun e he => (h e he).contDiffOn, fun t ht x v w => ?_⟩
    have he := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
    have hx := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
    have h1 := (h _ he).derivWithin_eq t ht _
      ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source hx)
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) x) x v)
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) x) x w)
    refine (derivWithin_congr (fun s _ =>
      (_root_.Riemannian.chartMetric_apply_mfderiv (g s) he hx v w).symm)
      (_root_.Riemannian.chartMetric_apply_mfderiv (g t) he hx v w).symm).trans (h1.trans ?_)
    exact congrArg _ (_root_.Riemannian.ricciTensor_eq_ricci (g t) he hx v w).symm

end Manifold

/-- The unit sphere of dimension `n` shrinks by the factor `1 - 2 (n - 1) t`. -/
theorem sphere {I : Set ℝ} (hI : I.OrdConnected) (hn : I.Nontrivial)
    (hpos : ∀ t ∈ I, 0 < 1 - 2 * ((n : ℝ) - 1) * t) :
    IsCoordinateFlowOn (fun t (y : EuclideanSpace ℝ (Fin n)) =>
      (1 - 2 * ((n : ℝ) - 1) * t) • centralMetric 1 y) I univ := by
  have hm := Published3.Riemannian.RoundSphere.isMetricOn (n := n)
  refine ⟨⟨hI, hn, isOpen_univ, ?_, fun t _ y _ v w => ?_, fun t ht y _ v hv => ?_⟩,
    fun t ht y _ v w => ?_⟩
  · have h1 : ContDiff ℝ ∞ (centralMetric (E := EuclideanSpace ℝ (Fin n)) 1) :=
      contDiffOn_univ.1 hm.contDiffOn
    have h2 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        1 - 2 * ((n : ℝ) - 1) * p.1 := by fun_prop
    exact (h2.smul (h1.comp contDiff_snd)).contDiffOn
  · simp only [smul_apply, hm.symm y v w]
  · exact mul_pos (hpos t ht) (hm.pos y (mem_univ y) v hv)
  · have h1 : HasDerivWithinAt (fun s : ℝ => (1 - 2 * ((n : ℝ) - 1) * s) * centralMetric 1 y v w)
        (-(2 * ((n : ℝ) - 1)) * centralMetric 1 y v w) I t := by
      simpa using (((hasDerivWithinAt_id t I).const_mul (2 * ((n : ℝ) - 1))).const_sub 1).mul_const
        (centralMetric 1 y v w)
    refine (h1.derivWithin
      (_root_.Riemannian.uniqueDiffWithinAt_of_ordConnected hI hn ht)).trans ?_
    rw [_root_.Riemannian.RicciSanity.ricci_const_smul (hpos t ht).ne',
      Published3.Riemannian.RoundSphere.ricci_eq]
    ring

/-- A metric at rest is a smooth family of metrics. -/
theorem isMetricFamilyOn_const {m : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ} (hm : _root_.Riemannian.IsMetricOn m U)
    (hI : I.OrdConnected) (hn : I.Nontrivial) : IsMetricFamilyOn (fun _ => m) I U :=
  ⟨hI, hn, hm.isOpen, hm.contDiffOn.comp contDiffOn_snd fun _ hp => hp.2,
    fun _ _ y _ => hm.symm y, fun _ _ => hm.pos⟩

/-- The sphere at rest is not a Ricci flow. -/
theorem not_static_sphere (I : Set ℝ) :
    ¬ IsCoordinateFlowOn (fun _ => centralMetric (E := EuclideanSpace ℝ (Fin 2)) 1) I univ := by
  intro h
  obtain ⟨t, ht⟩ := h.nontrivial.nonempty
  have h1 := h.derivWithin_eq t ht 0 (mem_univ _) (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 0 1)
  rw [derivWithin_fun_const, Published3.Riemannian.RoundSphere.ricci_eq] at h1
  have h2 := (Published3.Riemannian.RoundSphere.isMetricOn (n := 2)).pos 0 (mem_univ _)
    (EuclideanSpace.single 0 1) (by simp)
  norm_num at h1
  exact h2.ne' h1

/-- A flat metric that jumps to another flat metric is not a smooth family. -/
theorem not_jumping :
    ¬ IsMetricFamilyOn (fun t (_ : EuclideanSpace ℝ (Fin 1)) =>
      if t < 1 then innerSL ℝ else (2 : ℝ) • innerSL ℝ) univ univ := by
  intro h
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin 1),
      (innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ] _ →L[ℝ] ℝ) e e = 1 :=
    ⟨EuclideanSpace.single 0 1,
      (real_inner_self_eq_norm_sq (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).trans (by simp)⟩
  have h1 : Continuous fun t : ℝ => if t < 1 then (1 : ℝ) else 2 := by
    have h2 := h.contDiffOn.continuousOn
    rw [univ_prod_univ, continuousOn_univ] at h2
    refine (((h2.comp (continuous_id.prodMk (continuous_const (y := 0)))).clm_apply
      (continuous_const (y := e))).clm_apply (continuous_const (y := e))).congr fun t => ?_
    by_cases ht : t < 1 <;> simp [ht, he]
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (c := 3 / 2) h1 ⟨0, by norm_num⟩
    ⟨1, by norm_num⟩
  by_cases h2 : t < 1 <;> simp only [h2, if_true, if_false] at ht <;> norm_num at ht

/-- The family `t ⟨v, w⟩` degenerates at the time `0`. -/
theorem not_degenerate :
    ¬ IsMetricFamilyOn (fun t (_ : EuclideanSpace ℝ (Fin 1)) => t • innerSL ℝ) (Icc 0 1) univ :=
  fun h => by
    have := h.pos 0 (by simp) 0 (mem_univ _) (EuclideanSpace.single 0 1) (by simp)
    simp at this

/-- A single point is not an open set of positions. -/
theorem not_single_position :
    ¬ IsMetricFamilyOn (fun _ (_ : EuclideanSpace ℝ (Fin 1)) => innerSL ℝ) univ {0} :=
  fun h => not_isOpen_singleton 0 h.isOpen

/-- The positive definite form `v₀ w₀ + v₁ w₁ + v₀ w₁` on the plane is not symmetric. -/
theorem not_symmetric
    {B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hB : ∀ v w, B v w = v 0 * w 0 + v 1 * w 1 + v 0 * w 1) :
    ¬ IsMetricFamilyOn (fun _ _ => B) univ univ := fun h => by
  have := h.symm 0 (mem_univ _) 0 (mem_univ _) (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1)
  simp [hB] at this

end Published3.RicciFlow.CoordinateFlowSanity
