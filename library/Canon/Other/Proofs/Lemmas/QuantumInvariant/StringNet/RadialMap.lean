import Canon.Other.Proofs.Lemmas.Manifold.Surface.Orientation
import Canon.Other.Proofs.QuantumInvariant.StringNet.CollarInsertion

/-!
# Radial maps of the plane

A strictly increasing continuous change of radius that fixes `0` gives an injective continuous map
of the plane, joined to the identity by such maps; it therefore preserves orientation.
-/

open Set Filter Topology Function

noncomputable section

namespace Canon.StringNet

/-- A change of radius: continuous, strictly increasing and fixing `0`. -/
structure IsRadiusChange (f : ℝ → ℝ) : Prop where
  /-- It is continuous. -/
  continuous : Continuous f
  /-- It is strictly increasing. -/
  strictMono : StrictMono f
  /-- It fixes `0`. -/
  map_zero : f 0 = 0

variable {f g : ℝ → ℝ}

theorem IsRadiusChange.nonneg (hf : IsRadiusChange f) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ f r :=
  hf.map_zero.symm.le.trans (hf.strictMono.monotone hr)

theorem IsRadiusChange.comp (hg : IsRadiusChange g) (hf : IsRadiusChange f) :
    IsRadiusChange (g ∘ f) :=
  ⟨hg.continuous.comp hf.continuous, hg.strictMono.comp hf.strictMono,
    by simp [hf.map_zero, hg.map_zero]⟩

/-- Convex combinations with the identity are changes of radius. -/
theorem IsRadiusChange.interpolate (hf : IsRadiusChange f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsRadiusChange fun r => (1 - t) * r + t * f r := by
  refine ⟨(continuous_const.mul continuous_id).add (continuous_const.mul hf.continuous),
    fun a b h => ?_, by simp [hf.map_zero]⟩
  have h' := hf.strictMono h
  rcases ht.1.eq_or_lt with rfl | h0
  · simpa using h
  · have := mul_lt_mul_of_pos_left h' h0
    have := mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 ht.2)
    linarith

/-- The distance to the origin after a radial map. -/
theorem norm_radialMap (hf : IsRadiusChange f) (z : ℂ) : ‖radialMap f z‖ = f ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [radialMap, hf.map_zero]
  · rw [radialMap, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (hf.nonneg (norm_nonneg z)) (norm_nonneg z)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]

/-- Radial maps compose. -/
theorem radialMap_radialMap (hf : IsRadiusChange f) (g : ℝ → ℝ) (z : ℂ) :
    radialMap g (radialMap f z) = radialMap (g ∘ f) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [radialMap]
  · have h0 : 0 < f ‖z‖ := hf.map_zero.symm.trans_lt (hf.strictMono (norm_pos_iff.2 hz))
    rw [radialMap, norm_radialMap hf, radialMap, radialMap, ← mul_assoc, ← Complex.ofReal_mul,
      Function.comp_apply, div_mul_div_cancel₀ h0.ne']

/-- The identity change of radius gives the identity. -/
theorem radialMap_id (z : ℂ) : radialMap id z = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [radialMap]
  · simp [radialMap, norm_ne_zero_iff.2 hz]

/-- A radial map only depends on the change of radius at the distance of the point. -/
theorem radialMap_congr {z : ℂ} (h : f ‖z‖ = g ‖z‖) : radialMap f z = radialMap g z := by
  simp [radialMap, h]

/-- A radial map on a point over a point of the circle. -/
theorem radialMap_annulusPoint (f : ℝ → ℝ) (u : Circle) {t : ℝ} (ht : t < 2) :
    radialMap f (annulusPoint u t) = annulusPoint u (2 - f (2 - t)) := by
  rw [radialMap, norm_annulusPoint u ht.le, annulusPoint, annulusPoint, ← mul_assoc,
    ← Complex.ofReal_mul, div_mul_cancel₀ _ (by linarith : (2 - t : ℝ) ≠ 0), sub_sub_cancel]

/-- Radial maps are injective. -/
theorem radialMap_injective (hf : IsRadiusChange f) : Injective (radialMap f) := by
  intro z w h
  have hn : ‖z‖ = ‖w‖ := hf.strictMono.injective
    ((norm_radialMap hf z).symm.trans ((congrArg norm h).trans (norm_radialMap hf w)))
  rcases eq_or_ne z 0 with rfl | hz
  · exact (norm_eq_zero.1 (hn.symm.trans norm_zero)).symm
  · have h0 : 0 < f ‖z‖ := hf.map_zero.symm.trans_lt (hf.strictMono (norm_pos_iff.2 hz))
    rw [radialMap, radialMap, ← hn] at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (div_ne_zero h0.ne' (norm_ne_zero_iff.2 hz))) h

/-- A radial map moves a point to at most the absolute value of the new radius. -/
theorem norm_radialMap_le (g : ℝ → ℝ) (z : ℂ) : ‖radialMap g z‖ ≤ |g ‖z‖| := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [radialMap]
  · rw [radialMap, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_norm,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]

/-- The family of radial maps from the identity to the one of `f` is jointly continuous. -/
theorem continuous_radialMap_interpolate (hf : IsRadiusChange f) :
    Continuous fun x : ℝ × ℂ => radialMap (fun r => (1 - x.1) * r + x.1 * f r) x.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t, z⟩ => ?_
  have hc : Continuous fun x : ℝ × ℂ => (1 - x.1) * ‖x.2‖ + x.1 * f ‖x.2‖ :=
    ((continuous_const.sub continuous_fst).mul continuous_snd.norm).add
      (continuous_fst.mul (hf.continuous.comp continuous_snd.norm))
  rcases eq_or_ne z 0 with rfl | hz
  · rw [ContinuousAt]
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (g := fun x => |(1 - x.1) * ‖x.2‖ + x.1 * f ‖x.2‖|) (fun x => ?_) ?_)
    · simpa [radialMap] using norm_radialMap_le (fun r => (1 - x.1) * r + x.1 * f r) x.2
    · simpa [hf.map_zero] using hc.abs.tendsto (t, (0 : ℂ))
  · exact (Complex.continuous_ofReal.continuousAt.comp
      (hc.continuousAt.div continuous_snd.norm.continuousAt (norm_ne_zero_iff.2 hz))).mul
      continuous_snd.continuousAt

/-- Radial maps are continuous. -/
theorem continuous_radialMap (hf : IsRadiusChange f) : Continuous (radialMap f) := by
  have := (continuous_radialMap_interpolate hf).comp
    ((continuous_const (y := (1 : ℝ))).prodMk (continuous_id (X := ℂ)))
  refine this.congr fun z => ?_
  show radialMap (fun r => (1 - 1) * r + 1 * f r) z = _
  exact radialMap_congr (by ring)

/-- Radial maps preserve the orientation of the plane. -/
theorem isPlaneOrientationPreservingAt_radialMap (hf : IsRadiusChange f) (p : ℂ) :
    IsPlaneOrientationPreservingAt (radialMap f) p := by
  refine isPlaneOrientationPreservingAt_of_isotopy
    (fun t => radialMap fun r => (1 - t) * r + t * f r) (continuous_radialMap_interpolate hf)
    (fun t ht => radialMap_injective (hf.interpolate ht)) ?_ ?_ p
  · ext z
    refine (radialMap_congr ?_).trans (radialMap_id z)
    simp
  · ext z
    exact radialMap_congr (by simp)

/-- A radial map after a positive map of the plane is positive. -/
theorem isPositiveAt_radialMap_comp (hf : IsRadiusChange f) {h : ℂ → ℂ} {p : ℂ}
    (hh : SurfaceOrientation.plane.IsPositiveAt h p) (hc : ContinuousAt h p) :
    SurfaceOrientation.plane.IsPositiveAt (radialMap f ∘ h) p :=
  (SurfaceOrientation.isPositiveAt_plane (continuous_radialMap hf).continuousAt
    (isPlaneOrientationPreservingAt_radialMap hf (h p))).comp
    (SurfaceOrientation.IsPositiveAt.preserves hh) hc univ_mem
    (continuous_radialMap hf).continuousOn (radialMap_injective hf).injOn

/-- The change of radius of the inner graph is one. -/
theorem isRadiusChange_innerRadius : IsRadiusChange innerRadius :=
  ⟨continuous_id.min ((continuous_id.add continuous_const).div_const 3),
    fun a b h => min_lt_min h (by linarith), by norm_num [innerRadius]⟩

/-- The change of radius of the inserted graph is one. -/
theorem isRadiusChange_outerRadius : IsRadiusChange outerRadius :=
  ⟨(continuous_const.mul continuous_id).min ((continuous_id.add continuous_const).div_const 4),
    fun a b h => min_lt_min (by linarith) (by linarith), by norm_num [outerRadius]⟩

/-- Pushing inwards along the whole annulus is a radial map. -/
theorem collarShrink_id {z : ℂ} (hz : ‖z‖ ≤ 2) :
    collarShrink (fun _ : Unit => (id : ℂ → ℂ)) z = radialMap innerRadius z := by
  rw [collarShrink]
  split_ifs with h
  · exact congrArg (radialMap innerRadius) h.choose_spec.choose_spec.2
  · refine ((radialMap_congr ?_).trans (radialMap_id z)).symm
    have h1 : ‖z‖ < 1 := lt_of_not_ge fun h1 => h ⟨(), z, ⟨h1, hz⟩, rfl⟩
    simp only [innerRadius, id]
    exact min_eq_left (by linarith)

end Canon.StringNet
