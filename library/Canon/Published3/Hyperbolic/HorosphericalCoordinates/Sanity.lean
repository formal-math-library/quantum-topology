/-
Tests of the horospherical coordinates of hyperbolic 3-space.
-/
import Canon.Published3.Hyperbolic.HorosphericalCoordinates
import Canon.Hyperbolic.CompactCore
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Links3.Hyperbolic.Speed
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Horospherical coordinates, tested

* The distance of two points in the coordinates, and its infinitesimal form: the metric is
  `dt² + e^{2t} (dx₁² + dx₂²)`.
* The lines along which only `t` varies are geodesics of unit speed, and the surface `t = 0` is the
  horosphere of height one.
* The coordinates are positively oriented.
* Translations along the horospheres in the coordinates.
-/

namespace Published3.HorosphericalCoordinatesSanity

open Filter Topology Hyperbolic

/-- The point `(x₂ + i x₁, τ)` of the upper half-space has the coordinates `(-log τ, x₁, x₂)`. -/
theorem horosphericalCoordinates_mk (x y τ : ℝ) (hτ : 0 < τ) :
    horosphericalCoordinates (UpperHalfSpace.mk ⟨y, x⟩ τ hτ) = !₂[-Real.log τ, x, y] :=
  rfl

/-- The distance `d` of the points with coordinates `a` and `b` satisfies
`cosh d = cosh (a₀ - b₀) + e^{a₀ + b₀} ((a₁ - b₁)² + (a₂ - b₂)²) / 2`. -/
theorem cosh_dist_symm (a b : EuclideanSpace ℝ (Fin 3)) :
    Real.cosh (dist (horosphericalCoordinates.symm a) (horosphericalCoordinates.symm b)) =
      Real.cosh (a 0 - b 0) +
        Real.exp (a 0 + b 0) * ((a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2) / 2 := by
  rw [UpperHalfSpace.cosh_dist]
  change 1 + (Complex.normSq ((⟨a 2, a 1⟩ : ℂ) - ⟨b 2, b 1⟩) +
    (Real.exp (-a 0) - Real.exp (-b 0)) ^ 2) / (2 * Real.exp (-a 0) * Real.exp (-b 0)) = _
  have h : Complex.normSq ((⟨a 2, a 1⟩ : ℂ) - ⟨b 2, b 1⟩) = (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [h, Real.cosh_eq, neg_sub, Real.exp_sub, Real.exp_sub, Real.exp_neg, Real.exp_neg,
    Real.exp_add]
  have ha := (Real.exp_pos (a 0)).ne'
  have hb := (Real.exp_pos (b 0)).ne'
  field_simp
  ring

/-- The metric in the coordinates is `dt² + e^{2t} (dx₁² + dx₂²)`: the distance from the point `a`
to the point `a + s v`, divided by `s`, tends to the length of the vector `v` in this metric as `s`
decreases to `0`. -/
theorem tendsto_dist_div (a v : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun s : ℝ => dist (horosphericalCoordinates.symm a)
        (horosphericalCoordinates.symm (a + s • v)) / s) (𝓝[>] 0)
      (𝓝 √(v 0 ^ 2 + Real.exp (2 * a 0) * (v 1 ^ 2 + v 2 ^ 2))) := by
  refine tendsto_div_of_tendsto_sinh_sq (fun _ => dist_nonneg) (Real.sqrt_nonneg _) ?_
  have hd : ∀ s : ℝ, Real.sinh (dist (horosphericalCoordinates.symm a)
      (horosphericalCoordinates.symm (a + s • v)) / 2) ^ 2 = Real.sinh (v 0 / 2 * s) ^ 2 +
        s ^ 2 * (Real.exp (2 * a 0 + s * v 0) * (v 1 ^ 2 + v 2 ^ 2) / 4) := by
    intro s
    have h1 := cosh_dist_symm a (a + s • v)
    have h2 := Real.cosh_two_mul (dist (horosphericalCoordinates.symm a)
      (horosphericalCoordinates.symm (a + s • v)) / 2)
    have h3 := Real.cosh_two_mul (v 0 / 2 * s)
    rw [Real.cosh_sq', mul_div_cancel₀ _ two_ne_zero] at h2
    rw [Real.cosh_sq', show 2 * (v 0 / 2 * s) = s * v 0 by ring] at h3
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sub_add_cancel_left, even_two,
      Even.neg_pow, Real.cosh_neg, h2, h3] at h1
    rw [show a 0 + (a 0 + s * v 0) = 2 * a 0 + s * v 0 by ring] at h1
    linear_combination h1 / 2
  have h1 : HasDerivAt (fun s : ℝ => Real.sinh (v 0 / 2 * s)) (v 0 / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (v 0 / 2)).sinh
  have h2 : Tendsto (fun s : ℝ => Real.sinh (v 0 / 2 * s) / s) (𝓝[>] 0) (𝓝 (v 0 / 2)) := by
    refine ((hasDerivAt_iff_tendsto_slope.1 h1).mono_left
      (nhdsWithin_mono _ fun s hs => ne_of_gt hs)).congr fun s => ?_
    simp [slope_def_field]
  have h3 : Tendsto (fun s : ℝ => Real.exp (2 * a 0 + s * v 0) * (v 1 ^ 2 + v 2 ^ 2) / 4)
      (𝓝[>] 0) (𝓝 (Real.exp (2 * a 0 + 0 * v 0) * (v 1 ^ 2 + v 2 ^ 2) / 4)) := by
    have hc : Continuous fun s : ℝ => Real.exp (2 * a 0 + s * v 0) * (v 1 ^ 2 + v 2 ^ 2) / 4 := by
      fun_prop
    exact hc.continuousAt.mono_left nhdsWithin_le_nhds
  have h4 := (h2.pow 2).add h3
  rw [zero_mul, add_zero] at h4
  have h5 : (√(v 0 ^ 2 + Real.exp (2 * a 0) * (v 1 ^ 2 + v 2 ^ 2)) / 2) ^ 2 =
      (v 0 / 2) ^ 2 + Real.exp (2 * a 0) * (v 1 ^ 2 + v 2 ^ 2) / 4 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [h5]
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := (Set.mem_Ioi.1 hs).ne'
  rw [hd s]
  field_simp

/-- The lines along which only `t` varies are geodesics of unit speed. -/
theorem dist_symm_of_eq (t t' x y : ℝ) :
    dist (horosphericalCoordinates.symm !₂[t, x, y]) (horosphericalCoordinates.symm !₂[t', x, y]) =
      |t - t'| := by
  have h := cosh_dist_symm !₂[t, x, y] !₂[t', x, y]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_self] at h
  rw [← Real.cosh_abs (t - t')] at h
  refine Real.cosh_strictMonoOn.injOn (Set.mem_Ici.2 dist_nonneg) (Set.mem_Ici.2 (abs_nonneg _)) ?_
  simpa using h

/-- The horosphere of height one about `∞` is the surface `t = 0`. -/
theorem horosphere_one : horosphere 1 = {p | horosphericalCoordinates p 0 = 0} := by
  ext p
  have h : horosphericalCoordinates p 0 = -Real.log p.t := rfl
  rw [Set.mem_ofPred_eq, h, neg_eq_zero, horosphere]
  simp only [one_smul, Set.image_id', Set.mem_ofPred_eq]
  refine ⟨fun h => by rw [h, Real.log_one], fun h => ?_⟩
  exact Real.eq_one_of_pos_of_log_eq_zero p.t_pos h

/-- The coordinates are positively oriented: at every point the derivative of the map from them to
the coordinates `(x, y, τ)` of the half-space has positive determinant. -/
theorem exists_hasFDerivAt_det_pos (a : EuclideanSpace ℝ (Fin 3)) :
    ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3), 0 < L.det ∧
      HasFDerivAt (fun x => !₂[(horosphericalCoordinates.symm x).z.re,
        (horosphericalCoordinates.symm x).z.im, (horosphericalCoordinates.symm x).t]) L a := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 1, 0; -Real.exp (-a 0), 0, 0]
  refine ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) A, ?_,
    (hasStrictFDerivAt_euclidean.2 fun i => ?_).hasFDerivAt⟩
  · have h : (Matrix.toEuclideanCLM (𝕜 := ℝ) A).det = A.det := LinearMap.det_toLin _ _
    rw [h, Matrix.det_fin_three]
    simp [A, Real.exp_pos]
  · have h (j : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) j).hasStrictFDerivAt (x := a)
    fin_cases i
    · refine (h 2).congr_fderiv ?_
      ext v
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · refine (h 1).congr_fderiv ?_
      ext v
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · refine (h 0).neg.exp.congr_fderiv ?_
      ext v
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The horizontal translation by `w` adds `w` to the last two coordinates. -/
theorem horosphericalCoordinates_shift (w : ℂ) (p : UpperHalfSpace) :
    horosphericalCoordinates (UpperHalfSpace.shift w p) =
      horosphericalCoordinates p + !₂[0, w.im, w.re] := by
  change !₂[-Real.log p.t, (p.z + w).im, (p.z + w).re] =
    !₂[-Real.log p.t, p.z.im, p.z.re] + !₂[0, w.im, w.re]
  ext i
  fin_cases i <;> simp

end Published3.HorosphericalCoordinatesSanity
