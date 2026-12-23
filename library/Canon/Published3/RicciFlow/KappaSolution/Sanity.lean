/-
Tests for kappa-solutions of the Ricci flow.
-/
import Canon.Lemmas.Geometry.SpaceForm.Metric
import Canon.Lemmas.Links3.RicciFlow.RoundSolution
import Canon.Lemmas.Links3.RicciFlow.ScalarCurvature
import Canon.Lemmas.Links3.Riemannian.ConstantScalarCurvature
import Canon.Lemmas.Links3.Riemannian.FlatTorusCurvature
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.RicciFlow.MaximalFlow
import Canon.Lemmas.RicciFlow.Setting
import Canon.Lemmas.Riemannian.Warped
import Canon.Published3.RicciFlow.KappaSolution

/-!
# Tests for kappa-solutions

* The shrinking flow of a closed manifold of constant positive curvature, for example of a round
  sphere, is a `κ`-solution for some `κ`, and not for large `κ`.
* A static round sphere is none, as it is no Ricci flow, and static Euclidean space is none, as it
  is flat. There is none in dimension zero or one, and none for `κ ≤ 0`.
* The notion is kept by a shift of the time, by parabolic rescaling, and by a decrease of `κ`, and
  it does not look at positive times.
-/

namespace Published3.RicciFlow

open scoped Manifold ContDiff
open Bundle MeasureTheory Set
open _root_.Riemannian (HasConstantCurvature flatMetric homotheticFlow sphereRoundMetric)
open Published3.Riemannian (scalarCurvatureAt_of_hasConstantCurvature)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

section Examples

variable {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {k : ℝ}

/-- Example. The shrinking flow of a closed connected manifold of constant positive curvature is a
`κ`-solution for some `κ`. -/
theorem exists_isKappaSolution_of_constant [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hn : 2 ≤ n) (h : HasConstantCurvature g k) (hk : 0 < k) :
    ∃ κ > 0, IsKappaSolution κ (homotheticFlow g k) := by
  obtain ⟨v, hv, hv'⟩ := exists_isNoncollapsed_of_constant hn h hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨v, hv, hv, inferInstance, isRicciFlowOn_Iic_homotheticFlow hn h hk,
    fun J hJ _ => ⟨√(2 * n * (n - 1)) * k, fun t ht y => ?_⟩,
    fun t _ => _root_.Riemannian.IsComplete.of_compactSpace _, fun t ht y => ?_, fun t ht y => ?_,
    fun t ht ρ => IsNoncollapsed.scaleMetric hv' (homotheticFlow_factor_pos hn hk ht) ρ⟩
  · obtain ⟨l, hl, hle, hl'⟩ := hasConstantCurvature_homotheticFlow hn h hk (hJ ht)
    rw [hl'.curvatureNorm_eq, abs_of_pos hl]
    gcongr
  · obtain ⟨l, hl, -, hl'⟩ := hasConstantCurvature_homotheticFlow hn h hk ht
    exact isNonnegCurvatureOperator_of_constant hl' hl.le y
  · obtain ⟨l, hl, -, hl'⟩ := hasConstantCurvature_homotheticFlow hn h hk ht
    rw [scalarCurvatureAt_of_hasConstantCurvature hl']
    exact mul_pos (mul_pos (by linarith) (by linarith)) hl

/-- Example. The shrinking round sphere of dimension at least two is a `κ`-solution. -/
theorem exists_isKappaSolution_sphere (hn : 2 ≤ n) :
    ∃ κ > 0, IsKappaSolution κ (homotheticFlow (sphereRoundMetric n) 1) := by
  have : NeZero n := ⟨by omega⟩
  have := Manifold.connectedSpace_sphere n
  exact exists_isKappaSolution_of_constant hn
    (_root_.Riemannian.hasConstantCurvature_sphereRoundMetric n) one_pos

/-- Non-example. The constant matters: for large `κ` the shrinking sphere is not a
`κ`-solution. -/
theorem exists_not_isKappaSolution_sphere (hn : 2 ≤ n) :
    ∃ κ > 0, ¬ IsKappaSolution κ (homotheticFlow (sphereRoundMetric n) 1) := by
  obtain ⟨l, hl, hle, h⟩ := hasConstantCurvature_homotheticFlow hn
    (_root_.Riemannian.hasConstantCurvature_sphereRoundMetric n) one_pos le_rfl
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set B := √(2 * n * (n - 1)) with hB
  have hB0 : 0 < √B := Real.sqrt_pos.2 (Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith)))
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let _ : MeasurableSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := borel _
  have : BorelSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := ⟨rfl⟩
  set V := _root_.Riemannian.volumeMeasure (homotheticFlow (sphereRoundMetric n) 1 0)
    (_root_.Riemannian.ball (homotheticFlow (sphereRoundMetric n) 1 0) x (√B)⁻¹)
  have hV : V ≠ ⊤ := ((measure_mono (subset_univ _)).trans_lt
    (_root_.Riemannian.volumeMeasure_compact_lt_top _ isCompact_univ)).ne
  refine ⟨(V.toReal + 1) / (√B)⁻¹ ^ n, by positivity, fun hκ => ?_⟩
  have h1 := hκ.isNoncollapsed 0 self_mem_Iic (√B)⁻¹ x (√B)⁻¹ (inv_pos.2 hB0) le_rfl fun y _ => by
    rw [h.curvatureNorm_eq, abs_of_pos hl, ← hB, inv_pow, inv_inv,
      Real.sq_sqrt (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hle
  rw [div_mul_cancel₀ _ (by positivity)] at h1
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hV).1 h1
  linarith

/-- Non-example. The constant has to be positive. -/
theorem not_isKappaSolution_zero (n : ℕ) :
    ¬ IsKappaSolution 0 (homotheticFlow (sphereRoundMetric n) 1) := fun h => h.kappa_pos.false

/-- Non-example. A round sphere that does not move is no Ricci flow. -/
theorem not_isKappaSolution_static_sphere (hn : 2 ≤ n) (κ : ℝ) :
    ¬ IsKappaSolution κ fun _ => sphereRoundMetric n := fun h => by
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let v : TangentSpace (𝓡 n) x := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
  have hv : v ≠ 0 := fun hv0 => by
    have h0 : EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) = 0 := hv0
    simpa using congrArg norm h0
  have h1 := h.isRicciFlowOn.derivWithin_inner 0 self_mem_Iic x v v
  rw [(_root_.Riemannian.hasConstantCurvature_sphereRoundMetric n).ricciTensor_eq] at h1
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := mul_pos (by linarith : (0 : ℝ) < n - 1) ((sphereRoundMetric n).pos x v hv)
  have h3 : derivWithin (fun _ : ℝ => (sphereRoundMetric n).inner x v v) (Iic 0) 0 = 0 := by simp
  rw [h3, mul_one] at h1
  linarith

/-- Non-example. Euclidean space is flat. -/
theorem not_isKappaSolution_flat (n : ℕ) (κ : ℝ) :
    ¬ IsKappaSolution κ fun _ => flatMetric (EuclideanSpace ℝ (Fin n)) := fun h => by
  have h0 : HasConstantCurvature (flatMetric (EuclideanSpace ℝ (Fin n))) 0 :=
    fun _ he _ hy _ _ huv => SpaceForm.sectionalCurvature_innerSL he hy huv
  exact (h.scalarCurvatureAt_pos 0 self_mem_Iic 0).ne'
    ((scalarCurvatureAt_of_hasConstantCurvature h0 0).trans (mul_zero _))

/-- Non-example. So is a flat torus, which is a point in dimension zero. -/
theorem not_isKappaSolution_flatTorus (d : ℕ) (κ : ℝ) :
    ¬ IsKappaSolution κ fun _ => Manifold.FlatTorus.metric d := fun h => by
  have h0 : HasConstantCurvature (Manifold.FlatTorus.metric d) 0 := fun _ he _ _ _ _ _ => by
    simp [_root_.Riemannian.sectionalCurvature, FlatTorus.chartMetric_eq he,
      FlatTorus.curvature_const]
  exact (h.scalarCurvatureAt_pos 0 self_mem_Iic 0).ne'
    ((scalarCurvatureAt_of_hasConstantCurvature h0 0).trans (mul_zero _))

end Examples

section Properties

variable {g g' : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {κ : ℝ}

/-- The dimension is at least two. -/
theorem IsKappaSolution.two_le (h : IsKappaSolution κ g) : 2 ≤ n := by
  by_contra hn
  obtain ⟨x⟩ := h.connectedSpace.toNonempty
  have h0 : HasConstantCurvature (g 0) 0 := fun e _ y _ u v huv => by
    have := huv.fintype_card_le_finrank
    simp at this
    omega
  exact (h.scalarCurvatureAt_pos 0 self_mem_Iic x).ne'
    ((scalarCurvatureAt_of_hasConstantCurvature h0 x).trans (mul_zero _))

/-- Only the metrics at the times `t ≤ 0` matter. -/
theorem IsKappaSolution.congr (h : IsKappaSolution κ g) (hg : ∀ t ≤ 0, g' t = g t) :
    IsKappaSolution κ g' where
  kappa_pos := h.kappa_pos
  connectedSpace := h.connectedSpace
  isRicciFlowOn := h.isRicciFlowOn.congr hg
  hasBoundedCurvature J hJ hJ' := (h.hasBoundedCurvature J hJ hJ').imp fun C hC t ht => by
    rw [hg t (hJ ht)]
    exact hC t ht
  isComplete t ht := by
    rw [hg t ht]
    exact h.isComplete t ht
  isNonnegCurvatureOperator t ht := by
    rw [hg t ht]
    exact h.isNonnegCurvatureOperator t ht
  scalarCurvatureAt_pos t ht := by
    rw [hg t ht]
    exact h.scalarCurvatureAt_pos t ht
  isNoncollapsed t ht := by
    rw [hg t ht]
    exact h.isNoncollapsed t ht

/-- A `κ`-solution is a `κ'`-solution for every smaller positive constant `κ'`. -/
theorem IsKappaSolution.mono (h : IsKappaSolution κ g) {κ' : ℝ} (h0 : 0 < κ') (hle : κ' ≤ κ) :
    IsKappaSolution κ' g :=
  { h with
    kappa_pos := h0
    isNoncollapsed := fun t ht ρ x r hr hρ hR =>
      (ENNReal.ofReal_le_ofReal (by gcongr)).trans (h.isNoncollapsed t ht ρ x r hr hρ hR) }

/-- A `κ`-solution seen from an earlier time is a `κ`-solution. -/
theorem IsKappaSolution.comp_add (h : IsKappaSolution κ g) {t₀ : ℝ} (ht₀ : t₀ ≤ 0) :
    IsKappaSolution κ fun t => g (t + t₀) where
  kappa_pos := h.kappa_pos
  connectedSpace := h.connectedSpace
  isRicciFlowOn := by
    have h1 := (h.isRicciFlowOn.comp_sub (-t₀)).mono (J := Iic 0)
      (fun t ht => by simp only [mem_preimage, mem_Iic, sub_neg_eq_add]; linarith [mem_Iic.1 ht])
      ordConnected_Iic ⟨-1, by simp, 0, by simp, by norm_num⟩
    simpa only [sub_neg_eq_add] using h1
  hasBoundedCurvature J hJ hJ' := (h.hasBoundedCurvature ((· + t₀) '' J)
    (image_subset_iff.2 fun t ht => add_nonpos (hJ ht) ht₀)
    (hJ'.image (continuous_add_const t₀))).imp fun C hC t ht => hC _ (mem_image_of_mem _ ht)
  isComplete t ht := h.isComplete _ (add_nonpos ht ht₀)
  isNonnegCurvatureOperator t ht := h.isNonnegCurvatureOperator _ (add_nonpos ht ht₀)
  scalarCurvatureAt_pos t ht := h.scalarCurvatureAt_pos _ (add_nonpos ht ht₀)
  isNoncollapsed t ht := h.isNoncollapsed _ (add_nonpos ht ht₀)

/-- Parabolic rescaling: with `g t` also `c g (t / c)` is a `κ`-solution, for the same `κ`. -/
theorem IsKappaSolution.rescale (h : IsKappaSolution κ g) {c : ℝ} (hc : 0 < c) :
    IsKappaSolution κ fun t => _root_.Riemannian.scaleMetric (g (t / c)) c := by
  have ht' : ∀ t ∈ Iic (0 : ℝ), t / c ∈ Iic (0 : ℝ) := fun t ht =>
    div_nonpos_of_nonpos_of_nonneg ht hc.le
  have h1 := (h.isRicciFlowOn.rescale (inv_pos.2 hc)).mono (J := Iic 0)
    (fun t ht => mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hc.le) (mem_Iic.1 ht))
    ordConnected_Iic ⟨-1, by simp, 0, by simp, by norm_num⟩
  refine ⟨h.kappa_pos, h.connectedSpace, by simpa only [inv_inv, ← div_eq_inv_mul] using h1,
    fun J hJ hJ' => ?_, fun t ht => (h.isComplete _ (ht' t ht)).scaleMetric hc,
    fun t ht x => isNonnegCurvatureOperator_scaleMetric
      (h.isNonnegCurvatureOperator _ (ht' t ht) x) hc, fun t ht x => ?_,
    fun t ht ρ => IsNoncollapsed.scaleMetric (h.isNoncollapsed _ (ht' t ht)) hc ρ⟩
  · obtain ⟨C, hC⟩ := h.hasBoundedCurvature ((· / c) '' J)
      (image_subset_iff.2 fun t ht => ht' t (hJ ht)) (hJ'.image (continuous_id.div_const c))
    exact ⟨c⁻¹ * C, fun t ht x => (_root_.Riemannian.curvatureNorm_scaleMetric hc x).trans_le
      (mul_le_mul_of_nonneg_left (hC _ (mem_image_of_mem _ ht) x) (inv_nonneg.2 hc.le))⟩
  · rw [← scal_eq_scalarCurvatureAt, _root_.Riemannian.Global.scal_scaleMetric hc,
      scal_eq_scalarCurvatureAt]
    exact mul_pos (inv_pos.2 hc) (h.scalarCurvatureAt_pos _ (ht' t ht) x)

end Properties

end Published3.RicciFlow
