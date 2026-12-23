/-
Tests for straightening charts of a curve in a 3-manifold.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Published2.FlatPair.Chart
import Canon.Published2.FlatPair.Straightening
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Tests for straightening charts

* The plane circle in `ℝ³`, the standard trivial knot, has a straightening chart, in which half of
  the circle is an axis; and the third axis of `ℝ³` is straight.
* A straightening chart is none for the other orientation of the manifold, nor for the reversed
  curve.
* It is smooth, and its inverse is a flat chart of codimension two.
-/

namespace Published2.FlatPairStraighteningSanity

open Set Topology FlatPair Real
open scoped Manifold ContDiff

/-- The map `(x, y, t) ↦ (exp y cos (arctan t), exp y sin (arctan t), x)` of `ℝ³`. -/
noncomputable def circleChart (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[exp (x 1) * cos (arctan (x 2)), exp (x 1) * sin (arctan (x 2)), x 0]

/-- The Jacobian matrix of `circleChart`. -/
noncomputable def circleJacobian (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, exp (x 1) * cos (arctan (x 2)), -(exp (x 1) * sin (arctan (x 2)) * (1 / (1 + x 2 ^ 2)));
     0, exp (x 1) * sin (arctan (x 2)), exp (x 1) * cos (arctan (x 2)) * (1 / (1 + x 2 ^ 2));
     1, 0, 0]

theorem det_circleJacobian_pos (x : EuclideanSpace ℝ (Fin 3)) : 0 < (circleJacobian x).det := by
  have h : (circleJacobian x).det = exp (x 1) ^ 2 * (1 / (1 + x 2 ^ 2)) := by
    rw [circleJacobian, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val]
    linear_combination exp (x 1) ^ 2 * (1 / (1 + x 2 ^ 2)) * cos_sq_add_sin_sq (arctan (x 2))
  rw [h]
  positivity

theorem hasFDerivAt_circleChart (x : EuclideanSpace ℝ (Fin 3)) : HasFDerivAt circleChart
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (circleJacobian x))) x := by
  refine HasStrictFDerivAt.hasFDerivAt (hasStrictFDerivAt_euclidean.2 fun i => ?_)
  have h0 := (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasStrictFDerivAt (x := x)
  have h1 := (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasStrictFDerivAt (x := x)
  have h2 := (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasStrictFDerivAt (x := x)
  fin_cases i
  · refine (h1.exp.mul h2.arctan.cos).congr_fderiv ?_
    ext v
    simp [circleJacobian, Matrix.toEuclideanLin, Matrix.vecHead, Matrix.vecTail]
    ring
  · refine (h1.exp.mul h2.arctan.sin).congr_fderiv ?_
    ext v
    simp [circleJacobian, Matrix.toEuclideanLin, Matrix.vecHead, Matrix.vecTail]
    ring
  · refine h0.congr_fderiv ?_
    ext v
    simp [circleJacobian, Matrix.toEuclideanLin, Matrix.vecHead, Matrix.vecTail]

theorem det_toEuclideanLin (A : Matrix (Fin 3) (Fin 3) ℝ) :
    LinearMap.det (Matrix.toEuclideanLin A) = A.det := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

theorem contDiff_circleChart : ContDiff ℝ ∞ circleChart := by
  refine contDiff_euclidean.2 fun i => ?_
  have h : ∀ j, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  fin_cases i
  · exact (h 1).exp.mul (h 2).arctan.cos
  · exact (h 1).exp.mul (h 2).arctan.sin
  · exact h 0

theorem circleChart_mem_iff (x : EuclideanSpace ℝ (Fin 3)) :
    circleChart x ∈ Knot.unknot.carrier ↔ x 0 = 0 ∧ x 1 = 0 := by
  refine mem_iUnion.trans ⟨?_, fun ⟨h0, h1⟩ => ⟨0, arctan (x 2), ?_⟩⟩
  · rintro ⟨i, t, ht : Knot.unknotCurve t = circleChart x⟩
    have h0 : cos t = exp (x 1) * cos (arctan (x 2)) := congrArg (· 0) ht
    have h1 : sin t = exp (x 1) * sin (arctan (x 2)) := congrArg (· 1) ht
    refine ⟨(congrArg (· 2) ht).symm, exp_eq_one_iff _ |>.1 ?_⟩
    refine (sq_eq_sq₀ (exp_nonneg _) zero_le_one).1 ?_
    linear_combination cos_sq_add_sin_sq t - (cos t + exp (x 1) * cos (arctan (x 2))) * h0 -
      (sin t + exp (x 1) * sin (arctan (x 2))) * h1 -
      exp (x 1) ^ 2 * cos_sq_add_sin_sq (arctan (x 2))
  · change Knot.unknotCurve (arctan (x 2)) = circleChart x
    simp [circleChart, Knot.unknotCurve, h0, h1]

/-- The third axis of `ℝ³`, run upwards, is straight. -/
theorem isStraightening_id : IsStraightening (Manifold.Orientation.euclidean 3)
    {x | x 0 = 0 ∧ x 1 = 0} (fun t => !₂[0, 0, t]) id :=
  ⟨Function.injective_id, (Diffeomorph.refl (𝓡 3) _ ∞).isLocalDiffeomorph,
    Manifold.Orientation.preservesAt_id _, fun _ => Iff.rfl,
    ⟨id, continuous_id, strictMono_id, fun _ => rfl⟩⟩

theorem circleChart_injective : Function.Injective circleChart := by
  intro x y h
  have h0 : exp (x 1) * cos (arctan (x 2)) = exp (y 1) * cos (arctan (y 2)) := congrArg (· 0) h
  have h1 : exp (x 1) * sin (arctan (x 2)) = exp (y 1) * sin (arctan (y 2)) := congrArg (· 1) h
  have h3 : exp (x 1) = exp (y 1) := by
    refine (sq_eq_sq₀ (exp_nonneg _) (exp_nonneg _)).1 ?_
    linear_combination (exp (x 1) * cos (arctan (x 2)) + exp (y 1) * cos (arctan (y 2))) * h0 +
      (exp (x 1) * sin (arctan (x 2)) + exp (y 1) * sin (arctan (y 2))) * h1 -
      exp (x 1) ^ 2 * cos_sq_add_sin_sq (arctan (x 2)) +
      exp (y 1) ^ 2 * cos_sq_add_sin_sq (arctan (y 2))
  rw [h3] at h1
  have h5 := arctan_injective (injOn_sin (Ioo_subset_Icc_self (arctan_mem_Ioo _))
    (Ioo_subset_Icc_self (arctan_mem_Ioo _)) (mul_left_cancel₀ (exp_ne_zero _) h1))
  ext i
  fin_cases i
  exacts [congrArg (· 2) h, exp_injective h3, h5]

/-- The plane circle has a straightening chart: half of the circle becomes an axis. -/
theorem isStraightening_unknot : IsStraightening (Manifold.Orientation.euclidean 3)
    Knot.unknot.carrier (Knot.unknot 0) circleChart := by
  have hd : ∀ x, 0 < LinearMap.det (Matrix.toEuclideanLin (circleJacobian x)) := fun x =>
    (det_circleJacobian_pos x).trans_eq (det_toEuclideanLin _).symm
  refine ⟨circleChart_injective, fun x => ?_, fun x => ?_, circleChart_mem_iff,
    arctan, continuous_arctan, arctan_strictMono, fun t => ?_⟩
  · exact Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Filter.Eventually.of_forall fun y => contDiff_circleChart.contDiffAt)
      (hasFDerivAt_circleChart x) (LinearMap.equivOfDetNeZero _ (hd x).ne').bijective
  · refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [(hasFDerivAt_circleChart x).fderiv]
    exact hd x
  · change circleChart !₂[0, 0, t] = Knot.unknotCurve (arctan t)
    simp [circleChart, Knot.unknotCurve]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {K : Set M} {γ : ℝ → M}
  {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- The inverse of a straightening chart is a flat chart of codimension two. -/
theorem exists_isFlatChart (h : IsStraightening o K γ φ) :
    ∃ e : OpenPartialHomeomorph M (ℂ × ℝ), e.source = range φ ∧ IsFlatChart K e := by
  have hφ := h.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective h.injective
  have hp : ∀ i, Continuous fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  let c : EuclideanSpace ℝ (Fin 3) ≃ₜ ℂ × ℝ :=
    { toFun := fun x => (⟨x 0, x 1⟩, x 2)
      invFun := fun p => !₂[p.1.re, p.1.im, p.2]
      left_inv := fun x => by ext i; fin_cases i <;> rfl
      right_inv := fun p => rfl
      continuous_toFun := (Complex.equivRealProdCLM.symm.continuous.comp
        ((hp 0).prodMk (hp 1))).prodMk (hp 2)
      continuous_invFun := by fun_prop }
  refine ⟨(hφ.toOpenPartialHomeomorph φ).symm.transHomeomorph c, by simp, fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ : y ∈ range φ := by simpa using hy
  have hx : (hφ.toOpenPartialHomeomorph φ).symm (φ x) = x :=
    (hφ.toOpenPartialHomeomorph φ).left_inv (mem_univ x)
  simp [hx, c, h.mem_iff, Complex.ext_iff]
  exact Iff.rfl

/-- The third axis goes to points of `K`. -/
theorem map_axis_mem (h : IsStraightening o K γ φ) (t : ℝ) : φ !₂[0, 0, t] ∈ K :=
  (h.mem_iff _).2 ⟨rfl, rfl⟩

/-- A straightening chart is smooth. -/
theorem contMDiff (h : IsStraightening o K γ φ) : ContMDiff (𝓡 3) I ∞ φ :=
  h.isLocalDiffeomorph.contMDiff

/-- A straightening chart keeps the orientation of the manifold. -/
theorem not_isStraightening_neg (h : IsStraightening o K γ φ) : ¬ IsStraightening (-o) K γ φ :=
  fun h' => (h.preserves 0).not_neg (h'.preserves 0)

/-- A straightening chart along a curve without double points is none along the reversed curve. -/
theorem not_isStraightening_reverse (h : IsStraightening o K γ φ) (hγ : Function.Injective γ) :
    ¬ IsStraightening o K (fun t => γ (-t)) φ := by
  intro h'
  obtain ⟨τ, -, hτ, h1⟩ := h.exists_param
  obtain ⟨σ, -, hσ, h2⟩ := h'.exists_param
  have h3 : ∀ t, τ t = -σ t := fun t => hγ ((h1 t).symm.trans (h2 t))
  linarith [hτ zero_lt_one, hσ zero_lt_one, h3 0, h3 1]

end Published2.FlatPairStraighteningSanity
