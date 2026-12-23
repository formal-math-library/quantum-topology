/-
Tests of normalised metrics.
-/
import Canon.Lemmas.Geometry.SpaceForm.Metric
import Canon.Lemmas.Published5.Normalised
import Canon.Lemmas.Published5.ScalarCurvatureMap
import Canon.Lemmas.Published5.WrinkledMetric
import Canon.Lemmas.Riemannian.Geometrisation.IsometricImage
import Canon.Lemmas.Riemannian.Geometrisation.MetricCover
import Canon.Lemmas.Riemannian.Geometrisation.WarpedScalar
import Canon.Lemmas.Riemannian.WarpedFields
import Canon.Published5.RicciSurgery.Normalised
import Canon.Published5.RicciSurgery.SectionalCurvatures.Sanity
import Canon.Riemannian.VolumeMeasure.Sanity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Tests for `Published5.RicciSurgery.IsNormalised`
-/

namespace Published5.RicciSurgery.IsNormalised

open scoped Manifold ContDiff Real
open MeasureTheory Riemannian Set

/-- Euclidean space is normalised. -/
theorem flat : IsNormalised (flatMetric (EuclideanSpace ℝ (Fin 3))) where
  subset_Icc x := by
    have h : HasConstantCurvature (flatMetric (EuclideanSpace ℝ (Fin 3))) 0 :=
      fun _ he _ hy _ _ huv => SpaceForm.sectionalCurvature_innerSL he hy huv
    rw [sectionalCurvatures.of_hasConstantCurvature (by norm_num) h]
    norm_num
  le_volumeMeasure x := by
    rw [(VolumeMeasureSanity.flat_ball x one_pos).1, one_pow, ENNReal.ofReal_one, one_mul]
    exact ENNReal.half_le_self

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] {g : RiemannianMetric 3 M}

/-- The scalar curvature of a normalised metric lies between `-6` and `6`. -/
theorem abs_scalarCurvature_le (h : IsNormalised g) (x : M) : |scalarCurvature g x| ≤ 6 :=
  abs_scalarCurvature_le_six h x

/-- A normalised metric of constant curvature `κ` has `|κ| ≤ 1`. -/
theorem abs_le_one [Nonempty M] {κ : ℝ} (hκ : HasConstantCurvature g κ) (h : IsNormalised g) :
    |κ| ≤ 1 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have h1 := h.subset_Icc x
  rw [sectionalCurvatures.of_hasConstantCurvature (by norm_num) hκ, singleton_subset_iff] at h1
  exact abs_le.2 h1

/-- The total volume of a normalised metric is at least `2 π / 3`. -/
theorem le_volumeMeasure_univ [Nonempty M] (h : IsNormalised g) :
    ENNReal.ofReal (2 * π / 3) ≤ Riemannian.volumeMeasure g univ := by
  obtain ⟨x⟩ := ‹Nonempty M›
  refine le_trans ?_ ((h.le_volumeMeasure x).trans (measure_mono (subset_univ _)))
  rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos two_pos]
  exact ENNReal.ofReal_le_ofReal (by linarith)

variable [T2Space M] [CompactSpace M]

/-- Large multiples of a metric on a closed three-manifold are normalised, … -/
theorem exists_forall_scaleMetric (g : RiemannianMetric 3 M) :
    ∃ C > 0, ∀ c, C ≤ c → IsNormalised (scaleMetric g c) :=
  exists_forall_isNormalised g

/-- … and small multiples are not. -/
theorem exists_forall_not [Nonempty M] (g : RiemannianMetric 3 M) :
    ∃ C > 0, ∀ c ∈ Ioo 0 C, ¬ IsNormalised (scaleMetric g c) := by
  have := isFiniteMeasure_volumeMeasure g
  set V := (Riemannian.volumeMeasure g univ).toReal
  refine ⟨min 1 (V + 1)⁻¹, by positivity, fun c hc h => ?_⟩
  have h1 := h.le_volumeMeasure_univ
  rw [volumeMeasure_scaleMetric hc.1, Measure.smul_apply, smul_eq_mul,
    ← ENNReal.ofReal_toReal (measure_ne_top (Riemannian.volumeMeasure g) univ),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 : √c ≤ 1 := Real.sqrt_le_one.2 (hc.2.le.trans (min_le_left _ _))
  have h3 : √c ^ 3 ≤ (V + 1)⁻¹ := calc
    √c ^ 3 ≤ √c ^ 2 := pow_le_pow_of_le_one (Real.sqrt_nonneg c) h2 (by norm_num)
    _ ≤ _ := (Real.sq_sqrt hc.1.le).trans_le (hc.2.le.trans (min_le_right _ _))
  have h4 : √c ^ 3 * V ≤ 1 := (mul_le_mul_of_nonneg_right h3 ENNReal.toReal_nonneg).trans
    ((inv_mul_le_one₀ (by positivity)).2 (by linarith))
  linarith [Real.two_le_pi]

/-- An open subset `U` of `ℝ³` has a flat metric with unit balls inside the Euclidean ones, and as
large where the closed Euclidean ball lies in `U`. -/
theorem exists_flat_metric (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) :
    ∃ g : RiemannianMetric 3 U, (∀ x, sectionalCurvatures g x = {0}) ∧
      ∀ x : U, (Riemannian.volumeMeasure g (Riemannian.ball g x 1) ≤
          volume (Metric.ball (x : EuclideanSpace ℝ (Fin 3)) 1 ∩ U)) ∧
        (Metric.closedBall (x : EuclideanSpace ℝ (Fin 3)) 1 ⊆ U →
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ≤
            Riemannian.volumeMeasure g (Riemannian.ball g x 1)) := by
  obtain ⟨g, hg, -⟩ := exists_metric_restrict (flatMetric (EuclideanSpace ℝ (Fin 3))) U
  have hs := (Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) U).contMDiff.contMDiffOn
    (s := univ)
  have hball {x y : U} (h : y ∈ Riemannian.ball g x 1) :
      (y : EuclideanSpace ℝ (Fin 3)) ∈ Metric.ball (x : EuclideanSpace ℝ (Fin 3)) 1 := by
    have hp : IsPullbackMetric (flatMetric _) g Subtype.val :=
      ⟨Manifold.isLocalDiffeomorph_subtype_val U, hg⟩
    have := (hp.riemannianEDist_map_le x y).trans_lt h
    rw [riemannianEDist_flatMetric, edist_lt_ofReal] at this
    rwa [Metric.mem_ball, dist_comm]
  refine ⟨g, fun x => ?_, fun x => ?_⟩
  · have h0 : HasConstantCurvature (flatMetric (EuclideanSpace ℝ (Fin 3))) 0 :=
      fun _ he _ hy _ _ huv => SpaceForm.sectionalCurvature_innerSL he hy huv
    rw [← sectionalCurvatures.of_hasConstantCurvature (by norm_num) h0
      (x : EuclideanSpace ℝ (Fin 3))]
    exact (setOf_sectionalCurvature_eq g (flatMetric (EuclideanSpace ℝ (Fin 3))) isOpen_univ
      hs (fun z _ v w => hg z v w) (chart_mem_atlas _ x) (chart_mem_atlas _ _)
      (mem_chart_source _ x) trivial (mem_chart_source _ _)).symm
  have hvol : Riemannian.volumeMeasure g (Riemannian.ball g x 1) =
      volume (Subtype.val '' Riemannian.ball g x 1) := by
    have h := volumeMeasure_image_eq_of_isometricOn (g := g)
      (h := flatMetric (EuclideanSpace ℝ (Fin 3))) (Φ := U.openPartialHomeomorphSubtypeCoe ⟨x⟩)
      (by simpa using hs) isOpen_univ (by simp) (fun x _ v w => (hg x v w).symm)
      (measurableSet_ball g x 1) (subset_univ _)
    rw [VolumeMeasureSanity.flat] at h
    exact h.symm
  rw [hvol]
  constructor
  · refine measure_mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨hball hy, y.2⟩
  · intro hK
    rw [← Measure.addHaar_ball_center volume (x : EuclideanSpace ℝ (Fin 3))]
    refine measure_mono fun z hz => ?_
    obtain ⟨q, hq, hqz⟩ := exists_preimage_of_riemannianEDist_lt (g := g)
      (h := flatMetric (EuclideanSpace ℝ (Fin 3))) (Φ := U.openPartialHomeomorphSubtypeCoe ⟨x⟩)
      (p := x) (R := ENNReal.ofReal 1) (z := z) (by simpa using hs) one_pos
      (fun x _ v => by rw [one_pow, one_mul]; exact (hg x v v).le)
      (K := Subtype.val ⁻¹' Metric.closedBall (x : EuclideanSpace ℝ (Fin 3)) 1)
      ((Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hK)).2
        (isCompact_closedBall _ _))
      (by simp) (fun y hy => Metric.ball_subset_closedBall (hball hy))
      (by
        rw [ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_one]
        exact ball_subset_ball_flatMetric (x : EuclideanSpace ℝ (Fin 3)) 1 hz)
    exact ⟨q, hq, hqz⟩

/-- The bound on the volume is local: a connected flat manifold with a thin end is not normalised,
though it contains a whole Euclidean ball of radius one. -/
theorem exists_flat_not : ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (g : RiemannianMetric 3 U), IsConnected (U : Set (EuclideanSpace ℝ (Fin 3))) ∧
      (∀ x, sectionalCurvatures g x = {0}) ∧
      (∃ x, volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ≤
        Riemannian.volumeMeasure g (Riemannian.ball g x 1)) ∧ ¬ IsNormalised g := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨{p | p 0 < 0} ∪ {p | |p 2| < 1 / 20}, (isOpen_lt (by fun_prop) (by fun_prop)).union
      (isOpen_lt (by fun_prop) (by fun_prop))⟩
  have hU {p : EuclideanSpace ℝ (Fin 3)} : p ∈ U ↔ p 0 < 0 ∨ |p 2| < 1 / 20 := Iff.rfl
  obtain ⟨g, hg, h⟩ := exists_flat_metric U
  refine ⟨U, g, ?_, hg, ⟨⟨!₂[-2, 0, 0], hU.2 (.inl (by norm_num))⟩, (h _).2 fun p hp => ?_⟩,
    fun hn => ?_⟩
  · refine IsConnected.union ⟨!₂[-1, 0, 0], by simp, by simp⟩
      ((convex_halfSpace_lt (EuclideanSpace.proj 0).isLinear 0).isConnected ⟨!₂[-1, 0, 0], by simp⟩)
      (Convex.isConnected ?_ ⟨0, by simp⟩)
    simpa [preimage, Real.norm_eq_abs] using
      (convex_ball (0 : ℝ) (1 / 20)).linear_preimage (EuclideanSpace.proj 2 :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap
  · have h1 := (PiLp.norm_apply_le _ 0).trans (mem_closedBall_iff_norm.1 hp)
    refine hU.2 (.inl ?_)
    have h2 : |p 0 + 2| ≤ 1 := by simpa using h1
    linarith [(abs_le.1 h2).2]
  · have h1 := (hn.le_volumeMeasure ⟨!₂[2, 0, 0], hU.2 (.inr (by simp))⟩).trans (h _).1
    have h2 : Metric.ball (!₂[2, 0, 0] : EuclideanSpace ℝ (Fin 3)) 1 ∩ U ⊆
        WithLp.ofLp ⁻¹' Set.pi univ fun i => Ioo (![1, -1, -1 / 20] i) (![3, 1, 1 / 20] i) := by
      rintro p ⟨hp, hpU⟩
      have h1 (i) := abs_lt.1 ((PiLp.norm_apply_le _ i).trans_lt (mem_ball_iff_norm.1 hp))
      have h2 : -1 < p 0 - 2 ∧ p 0 - 2 < 1 := by simpa using h1 0
      have h3 : -1 < p 1 ∧ p 1 < 1 := by simpa using h1 1
      have h4 := abs_lt.1 ((hU.1 hpU).resolve_left (by linarith))
      intro i _
      fin_cases i <;> simp <;> constructor <;> linarith
    have h3 := h1.trans (measure_mono h2)
    rw [(PiLp.volume_preserving_ofLp _).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo,
      EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos two_pos,
      Fin.prod_univ_three] at h3
    simp only [Matrix.cons_val] at h3
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h3
    linarith [Real.two_le_pi]

/-- A bound on the scalar curvature is not enough: `ℝ³` has a metric whose scalar curvature lies
between `-4` and `4` and whose unit balls are large that is not normalised. -/
theorem exists_abs_scalarCurvature_le_not : ∃ g : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3)),
    (∀ x, |scalarCurvature g x| ≤ 4) ∧
    (∀ x, volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) / 2 ≤
      Riemannian.volumeMeasure g (Riemannian.ball g x 1)) ∧ ¬ IsNormalised g := by
  set f : ℝ → ℝ := fun r => 21 / 20 + Real.cos (6 * r) / 20 with hf
  have hd (r : ℝ) : HasDerivAt f (-(3 / 10) * Real.sin (6 * r)) r := by
    have := ((((hasDerivAt_id r).const_mul 6).cos).div_const 20).const_add (21 / 20)
    exact this.congr_deriv (by simp; ring)
  have hdd : deriv (deriv f) = fun r => -(9 / 5) * Real.cos (6 * r) := by
    rw [funext fun r => (hd r).deriv]
    funext r
    have := (((hasDerivAt_id r).const_mul 6).sin).const_mul (-(3 / 10))
    exact (this.congr_deriv (by simp; ring)).deriv
  have hf1 (r : ℝ) : 1 ≤ f r ∧ f r ≤ 11 / 10 := by
    have h1 := Real.neg_one_le_cos (6 * r)
    have h2 := Real.cos_le_one (6 * r)
    constructor <;> simp only [hf] <;> linarith
  have hf0 (r : ℝ) : f r ≠ 0 := (one_pos.trans_le (hf1 r).1).ne'
  have hfs {n} : ContDiff ℝ n f := by
    simp only [hf]
    fun_prop
  obtain ⟨g, hg⟩ := exists_metric_inner_eq
    (contDiff_warpedMetric (h := fun _ => 1) hfs contDiff_const)
    (fun y u v => warpedMetric_comm _ _ y u v)
    (fun y u hu => warpedMetric_self_pos (hf0 _) one_ne_zero hu)
  have hle (y v : EuclideanSpace ℝ (Fin 3)) : inner ℝ v v ≤ warpedMetric f (fun _ => 1) y v v ∧
      warpedMetric f (fun _ => 1) y v v ≤ (11 / 10) ^ 2 * inner ℝ v v := by
    have h1 := hf1 (y 0)
    have h2 := mul_le_mul_of_nonneg_right (one_le_pow₀ h1.1 (n := 2)) (sq_nonneg (v 1))
    have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans h1.1) h1.2 2)
      (sq_nonneg (v 1))
    rw [warpedMetric_apply, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    constructor <;> linarith [sq_nonneg (v 0), sq_nonneg (v 2)]
  refine ⟨g, fun x => ?_, fun x => ?_, fun h => ?_⟩
  · rw [scalarCurvature.eq_scal, scal_eq_coord_scal, funext hg, Coord.scal_warpedMetric
      hfs.contDiffAt contDiffAt_const (hf0 _) one_ne_zero, hdd]
    have h1 := hf1 (x 0)
    have h2 := abs_le.1 (Real.abs_cos_le_one (6 * x 0))
    simp only [deriv_const', deriv_const, zero_div, add_zero, mul_zero]
    rw [abs_le, ← mul_div_assoc, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
    constructor <;> linarith
  · have hb : Metric.closedBall x (9 / 10) ⊆ Riemannian.ball g x 1 := by
      have h1 : Riemannian.ball (flatMetric _) x (10 / 11) ⊆ Riemannian.ball g x 1 := by
        simpa using ball_subset_ball_of_inner_le (flatMetric (EuclideanSpace ℝ (Fin 3))) g
          (c := 11 / 10) (by norm_num) (fun y v => by rw [hg]; exact (hle y v).2) x (10 / 11)
      exact (Metric.closedBall_subset_ball (by norm_num)).trans
        ((ball_subset_ball_flatMetric x _).trans h1)
    have hv := volumeMeasure_image_le (g := g) (h := flatMetric (EuclideanSpace ℝ (Fin 3)))
      (Φ := .refl _) contMDiffOn_id zero_le_one
      (fun y _ v => by
        rw [Global.comapForm_apply, OpenPartialHomeomorph.refl_apply, mfderiv_id, hg, one_pow,
          one_mul]
        exact (hle y v).1) (isCompact_closedBall x (9 / 10)) (subset_univ _)
    rw [VolumeMeasureSanity.flat, ENNReal.ofReal_one, one_pow, one_mul,
      show OpenPartialHomeomorph.refl _ '' Metric.closedBall x (9 / 10) = _ from image_id _,
      Measure.addHaar_closedBall volume x (by norm_num), finrank_euclideanSpace_fin] at hv
    refine le_trans ?_ (hv.trans (measure_mono hb))
    rw [ENNReal.div_eq_inv_mul]
    gcongr
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · have h1 : sectionalCurvature (warpedMetric f fun _ => 1) 0 (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 1 1) = 18 / 11 := by
      rw [sectionalCurvature, Coord.apply_curvature_warpedMetric hfs.contDiffAt
        contDiffAt_const (hf0 _) one_ne_zero, warpedMetric_gram, hdd]
      simp [hf]
      norm_num
    have h2 : (18 / 11 : ℝ) ∈ sectionalCurvatures g 0 := by
      refine ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
        LinearIndependent.pair_iff.2 fun s t hst => ⟨by simpa using congrArg (fun v => v 0) hst,
          by simpa using congrArg (fun v => v 1) hst⟩, ?_⟩
      rwa [show AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner (chartAt _ 0) = _ from
        funext fun z => (chartMetric_of_symm_eq_id g.inner rfl z).trans (hg z)]
    linarith [(h.subset_Icc 0 h2).2]

end Published5.RicciSurgery.IsNormalised
